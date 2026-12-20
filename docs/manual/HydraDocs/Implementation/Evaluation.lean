import HydraNixExecution.Agent
import HydraCompletionPostgres.Reserved
import HydraCompletionApi.ResourceReservation.Json
import HydraCompletionSQLite.ResourceReserved
import HydraCompletionSQLite.ResourceReserved.Turnover
import HydraQueueSQLite.DurableQueue.Cursor
import HydraQueue.NamedEvaluationConsumer
import HydraQueueSQLite.NamedEvaluationConsumer
import HydraQueueSQLite.NamedEvaluationMaterialization
import HydraQueuePostgres.NamedEvaluationMaterialization
import HydraQueueLaws.NamedEvaluationConsumer.JoinedRetry
import HydraQueueLaws.NamedEvaluationConsumer.JoinedRetry.Apply
import HydraQueuePostgres.NamedEvaluationConsumer.Retry
import HydraQueuePostgres.NamedEvaluationConsumer.Retry.Successor
import HydraQueuePostgres.NamedEvaluationConsumer.Retry.Successor.Retirement
import HydraSystemLaws.Queue.NamedEvaluationMaterialization.Delivery
import HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Interrupted
import HydraSystemLaws.Queue.NamedEvaluationMaterialization.ReceiptOrigin
import HydraQueueSQLiteLaws.NamedEvaluationMaterialization.OpenPrefix
import HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Prior
import HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Progress
import HydraSystemLaws.Queue.NamedEvaluationMaterialization.RangeRecovery
import HydraSystemLaws.Queue.NamedEvaluationMaterialization.Recovery
import HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Refinement
import HydraQueueSQLite.NamedEvaluationMaterialization.Journal
import HydraEvaluationNixCacheLaws.ManagedIets.JoinReceipt
import HydraEvaluationShards.ParallelEvaluation
import HydraSystemLaws.EvaluationRpc.ParallelEvaluation.Observation
import HydraEvaluationRpcLaws.Page.Observation
import HydraEvaluationRpcLaws.ReportRanges.Fallback
import HydraEvaluationRpcLaws.ReportRanges.Serving
import HydraEvaluationRpcLaws.ReportRanges.Origin
import HydraEvaluationRpcLaws.ReportRanges.PostgresFrontier
import HydraEvaluationLaws.Remote.Inbox
import HydraEvaluationLaws.Remote.JournalPrefix
import HydraQueueNixLaws.ReportMaterialization.Derivation.Query
import HydraRegistryLaws.Protocol.EvaluationRecovery
import HydraRegistryPostgres.RealizationRegistration
import HydraRegistry.RealizationHandoff
import HydraAdmission.RemoteEvaluationWork
import HydraAdmission.RemoteEvaluationWork.Descriptor
import HydraAdmissionRpc.RemoteEvaluationWork.Grpc
import HydraAdmission.RemoteEvaluationWork.NamedCapacity
import HydraAdmission.RemoteEvaluationWork.NamedCapacity.Binding
import HydraSystemLaws.Registry.RemoteEvaluationWork.NamedCapacity.Restart
import HydraSystemLaws.Registry.RemoteEvaluationWork.NamedCapacity.Restart.Edit
import HydraSystemLaws.RemoteEvaluationWork.NamedCapacity.Restart
import HydraSystemLaws.RemoteEvaluationWork.NamedCapacity.Restart.Settlement
import HydraRegistryLaws.RemoteEvaluationWork.NamedCapacity.Settlement
import HydraRegistryLaws.RemoteEvaluationWork.NamedCapacity.StartObservation
import HydraAdmission.RemoteEvaluationWork.Quiescence
import HydraQueue.ReportMaterialization
import HydraQueue.ReportMaterialization.Core
import HydraQueueSQLiteLaws.ReportMaterialization.Streaming
import HydraRegistrySQLite.RealizationRegistration
import HydraRegistryShardSQLite.IetsCoverage
import HydraRegistryShardSQLiteLaws.ShardAuthority.IetsCoverage
import HydraRegistryShardSQLite.IetsRun
import HydraRegistryShardSQLiteLaws.ShardAuthority.IetsRun
import HydraRegistryShardSQLite.IetsRun.Audit
import HydraEvaluationShards.ShardAuthority.JournalBinding
import HydraRegistryShards.ShardAuthority.Materialize
import HydraEvaluationLaws.ShardAuthority.Replacement
import HydraRegistryShardSQLite.Replacement
import HydraRegistryShardSQLite.ReplayCheckpoint
import HydraRegistryShardSQLite.Registry
import HydraRegistryShardSQLiteLaws.ShardAuthority.Materialization
import HydraRegistryShardSQLiteLaws.ShardAuthority.Refinement
import HydraRegistryShardSQLiteLaws.ShardAuthority.ReportRefinement
import HydraRegistryShardSQLiteLaws.ShardAuthority.SQLite
import HydraRegistryShardSQLite.Sealing
import HydraRegistryShardSQLiteLaws.ShardAuthority.Sealing
import HydraEvaluation.Capture
import HydraNixApi.DerivationEvidence
import HydraNixApi.Outputs
import HydraNixApi.DerivationJson
import HydraEvaluationNixCache.DerivationPublication
import HydraEvaluationNixCache.DerivationPublication.Repair
import HydraEvaluationNixCacheLaws.DerivationPublication.Repair
import HydraEvaluationNixCacheLaws.IetsInventoryProfile.Manifest
import HydraEvaluationNixCacheLaws.IetsJournal
import HydraWebGatewayLaws.Jobsets.ShardConfig
import HydraStoreNixLaws.ArtifactTransfer
import HydraEvaluationPostgresLaws.Protected.Reads
import HydraNixLaws.Iets
import HydraNixLaws.IetsContext
import HydraEvaluationSQLite.DerivationPublication.Repair
import HydraEvaluationRpc.Grpc
import HydraEvaluationRpc.Grpc.Endpoint
import HydraEvaluation.ReportRanges
import HydraEvaluationLaws.ReportRanges.Conversation
import HydraEvaluationLaws.ReportRanges.History
import HydraEvaluationLaws.ReportRanges.JournalPull
import HydraEvaluationLaws.ReportRanges.Poll
import HydraEvaluation.ReportRanges.Reader
import HydraEvaluationLaws.ReportRanges.Refinement
import HydraEvaluationSQLiteLaws.ReportRanges
import HydraEvaluationLaws.ReportRanges.Seal
import HydraEvaluationLaws.ReportRanges.Session
import HydraEvaluationRpc.Grpc.Start
import HydraSystemLaws.EvaluationRpc.Start.Observation
import HydraSystemLaws.EvaluationRpc.Start.Replay
import HydraEvaluationNixCache.IetsBackend
import HydraNix.IetsContext
import HydraEvaluation.IetsInventory
import HydraEvaluationLaws.IetsInventory.Agreement
import HydraEvaluationNixCache.IetsInventoryJournal
import HydraEvaluation.IetsInventoryJournal.Partition
import HydraEvaluationNixCache.IetsInventoryLive
import HydraEvaluationApi.ExecutionEvidence
import HydraEvaluation.IetsInventoryProfile
import HydraEvaluation.IetsInventoryProfile.Binding
import HydraEvaluationNixCache.IetsInventoryProfile.Manifest
import HydraEvaluationNixCache.IetsJournal
import HydraEvaluationLaws.IetsStats
import HydraIngestion.Ingestion
import HydraEvaluationNixCache.InputStaging
import HydraEvaluationApi.Journal
import HydraEvaluationApi.JournalAuthority
import HydraEvaluationSQLite.JournalAuthority
import HydraEvaluationLinux.ManagedIets
import HydraEvaluationLinux.ManagedIets.Detached
import HydraEvaluationLinuxLaws.ManagedIets
import HydraEvaluationLinuxLaws.Runtime.ManagedIets.Observation
import HydraEvaluationLinuxLaws.Runtime.ManagedIets.Replay
import HydraEvaluationNixCache.NixEvalJobs
import HydraEvaluationPostgres.Journal
import HydraEvaluationPostgres.Protected
import HydraEvaluationPostgres.Protected.Reads
import HydraEvaluationApi.Prelaunch
import HydraEvaluationNixCache.Profiles
import HydraSystemLaws.Profiles.Attribution
import HydraEvaluationApi.Profiles.Binding
import HydraSystemLaws.Profiles.ManagedObservation
import HydraIngestion.Remote
import HydraEvaluationApi.Remote.RecoveryPrefix
import HydraEvaluationLaws.Remote.Poll
import HydraEvaluationSQLite.Journal
import HydraEvaluationSQLiteLaws.Journal
import HydraEvaluationLaws.ShardPlanner
import HydraEvaluationLinux.Usage
import HydraEvaluation.Usage.Execution
import HydraEvaluationSession.Protocol.EvaluationPrelaunch
import HydraEvaluationLaws.Protocol.EvaluationPrelaunch
import HydraStore.ArtifactTransfer
import HydraTransport.Grpc
import HydraWeb.Jobsets.Durable
import HydraWeb.Jobsets.DurableEvaluator
import HydraWeb.Jobsets.EvaluationAdmission
import HydraWeb.Jobsets.IetsDurableEvaluator
import HydraWeb.Jobsets.PostgresMode
import HydraWeb.Jobsets.ShardConfig
import HydraWeb.Jobsets.Sharded
import HydraWeb.Jobsets.Remote
import HydraWebGatewayLaws.Jobsets.ShardReattachment
import HydraEvaluationLaws.Remote.PageHistory
import HydraEvaluationLaws.Remote.Replay
import VersoBlueprint
import VersoManual
import HydraEvaluationLaws.ReportRanges.Reader
import HydraEvaluationNixCacheLaws.InputStaging
import HydraEvaluationNixCacheLaws.Profiles
import HydraQueuePostgresLaws.NamedEvaluationConsumer
import HydraQueuePostgresLaws.NamedEvaluationConsumer.Retry
import HydraQueuePostgresLaws.NamedEvaluationConsumer.Retry.Successor
import HydraQueuePostgresLaws.NamedEvaluationConsumer.Retry.Successor.Retirement
import HydraQueuePostgresLaws.NamedEvaluationMaterialization
import HydraWebGatewayLaws.Jobsets.IetsDurableEvaluator
import HydraWebGatewayLaws.Jobsets.Remote

open Verso.Genre Manual
open Informal

set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Evaluation and reports" =>
%%%
tag := "evaluation-implementations"
%%%

:::table +header
* * Operation
  * Implementation
  * Limit
* * Run a profile
  * {bpref "durable-jobset-evaluator-adapter"}[Iets or `nix-eval-jobs`], direct or managed
  * Replay requires the original provider binding.
* * Decode
  * {bpref "iets-report-stream"}[Iets stream]
  * Output path may be unknown.
* * Capture
  * {bpref "evaluator-journal-capture"}[Attempt journal]
  * A prefix need not cover all jobs.
* * Replay
  * {bpref "protected-journal-pull"}[Page and range reads]
  * Requires one stable history.
* * Merge
  * {bpref "sqlite-shard-frontier"}[Shard frontier]
  * Ownership restricts eligible reports.
* * Dispatch
  * {bpref "named-capacity-evaluator-dispatch"}[Named capacity]
  * Release needs quiescence.
* * Export
  * {bpref "producer-derivation-publication"}[Derivation publication]
  * Each report can outlive its closure.
* * Register
  * {bpref "named-report-checkpoint"}[Report checkpoint]
  * Replay can repeat calls.
:::

The {ref "local-evaluator-comparison"}[local comparison] runs both providers on the same inputs. The {ref "report-registration-protocol"}[checkpoint protocol] specifies what must survive replay. The {ref "check-open-producer"}[open evaluation checks] cover admission before producer exit.

# `iets` evaluation adapter
%%%
tag := "iets-evaluator-adapter"
%%%

The {ref "evaluation-interface"}[evaluation adapter] streams `iets eval-jobs` through Lean process handles.

The caller binds each report to an invocation and evaluation store. The pinned `iets` executable instantiates over a Nix worker connection. See {ref "candidate-nix-backends"}[store and build transports].

:::group "evaluator-backend"
`iets` evaluation
:::

:::definition "iets-job-reports" (parent := "evaluator-backend") (lean := "Hydra.Evaluator.Iets.Report, Hydra.Evaluator.Iets.parseLine")
Decode one JSON line per observation.

* Job — segmented attribute path, derivation path and named outputs with optional paths.
* Error — attribute path, diagnostic and fatal flag.
:::

:::definition "iets-report-stream" (parent := "evaluator-backend") (uses := "iets-job-reports") (lean := "Hydra.Evaluator.Iets.run")
The reader waits for the consumer to finish each decoded line before reading the next. A malformed line or a callback error stops consumption. If the process later exits unsuccessfully, the earlier reports remain observations. `Iets.run` returns the outcome separately.
:::

:::definition "iets-evaluation-backend" (parent := "evaluator-backend") (uses := "iets-report-stream, evaluator-report-interface") (lean := "Hydra.Evaluator.Iets.backend")
Each streamed event pairs the original line with its report. The decoded report determines job name and answer.
:::

## From reported costs to discovery evidence

:::definition "iets-attribute-cost" (parent := "evaluator-backend") (uses := "iets-job-reports") (lean := "Hydra.Evaluator.IetsStats.Observation, Hydra.Evaluator.IetsStats.observations")
Either per-attribute reading can be absent without blocking discovery. Replaying a committed page reproduces the same samples keyed by journal, attempt, source, attribute and ordinal.
:::

:::definition "evaluator-cgroup-usage" (parent := "evaluator-backend") (uses := "scoped-cpu-accounting") (lean := "Hydra.Evaluator.Usage.Execution, Hydra.Evaluator.Usage.observeLinuxCgroup")
CPU microseconds and peak charged memory describe one physical execution in a caller-attested dedicated, terminated Linux cgroup. Missing readings stay explicit. Deployment must provide and retain the group and account separately for work outside it.
:::

:::theorem "report-table-refinement" (parent := "evaluator-backend") (uses := "accepted-report-prefix") (lean := "Hydra.Evaluator.Ingestion.ReportTable.interpret_initial, Hydra.Evaluator.Ingestion.ReportTable.interpret_offer, Hydra.Evaluator.Ingestion.ReportTable.interpret_finish")
Hash lookup denotes a partial function on segmented paths. The empty table denotes the initial prefix. Interpretation preserves offer dispositions, successor prefixes and finishing.
:::

:::theorem "iets-positive-discovery-refinement" (parent := "evaluator-backend") (uses := "report-table-refinement, job-membership") (lean := "Hydra.Controller.PositiveDiscovery.check, Hydra.Controller.PositiveDiscovery.Citation.membership, Hydra.Controller.PositiveDiscovery.Citation.record_lookup")
A materialized open prefix suffices. The citation checks attempt, immutable journal binding, first ordinal for the segmented name and exact accepted positive answer. Recording a compatible result preserves input provenance given a provisioned binding to source, execution context and journal authority.
:::

:::theorem "iets-cited-discovery" (parent := "evaluator-backend") (uses := "iets-finite-discovery-coverage, iets-live-inventory-capture") (lean := "Hydra.Evaluator.IetsInventoryJournal.Sealed.Cites, Hydra.Evaluator.IetsInventoryJournal.Sealed.prefix_event, Hydra.Evaluator.IetsInventoryJournal.Sealed.project_replay, Hydra.Evaluator.IetsInventoryJournal.Projection.report_cited, Hydra.Evaluator.IetsInventoryJournal.Projection.omission_cited, Hydra.Evaluator.IetsInventoryJournal.Sealed.cover_of_eqOn, Hydra.Evaluator.IetsInventoryJournal.Sealed.cover_iff_eqOn")
In a projected mixed journal, each report and each inventory used to justify an omission cites its producer and physical ordinal below the terminal count. The bytes there decode under this invocation to the cited event. When bytes accepted before exit are a prefix of the replay, each earlier event survives at the same ordinal even if the terminal records failure.

Fix a successful projection and a separately requested finite list of segmented names. If discovery agrees with any assignment of jobs and absences on that list, the checker accepts it. A diagnostic or an unknown answer rules out such agreement. Conversely, assume one tree in which retained positives at requested names are genuine, retained inventories excluding requested names faithfully enumerate their slices and every requested job requires every edge along its path. Then acceptance implies agreement with that tree on the list.

In `IetsInventoryLive.lean`, `blocked.hidden` and `good` name the same derivation. Evaluating `blocked.recurseForDerivations` throws. With ordinary recursion the pinned collector exits successfully, reports a diagnostic at `blocked` and leaves `blocked.hidden` unknown. With `--force-recurse` on the same expression it reports the job and the diagnostic at the throwing attribute. Both runs preserve the pre-seal `good` bytes and ordinal and certify a separate missing root child. The traversal choice belongs to the launch binding.
:::

:::theorem "iets-required-job-paths" (parent := "evaluator-backend") (uses := "iets-cited-discovery") (lean := "Hydra.Evaluator.IetsInventoryJournal.JobRequirement, Hydra.Evaluator.IetsInventoryJournal.requiredPaths, Hydra.Evaluator.IetsInventoryJournal.mem_requiredPaths, Hydra.Evaluator.IetsInventoryJournal.Sealed.requireJobs, Hydra.Evaluator.IetsInventoryJournal.Sealed.requireJobs_cited, Hydra.Evaluator.IetsInventoryJournal.Sealed.requireJobs_iff")
Supply each required job and its required member paths independently of the collector. In one successfully projected mixed journal, the check requires a positive job row at every target and member. Each row cites the original producer, ordinal and bytes. Assuming those positives are genuine for one input, the check succeeds exactly when discovery agrees with that input on the supplied paths and every path names a job.

In `IetsInventoryJournal.lean`, two pinned collector runs emit the same named results for an aggregate at `["nested", "literal.dot"]`. One expression names the job `member` and the other names `missing`. The first request succeeds. A witnessed absence decides `missing` but cannot satisfy the second request. Omitting that obligation would admit the second run. A diagnostic, an unobserved member, a late fatal error or an unsuccessful exit also blocks the corresponding check. In `IetsInventoryLive.lean`, only forced traversal supplies both required paths despite both runs exiting successfully.
:::

The caller must establish which aggregate edges and transitive members the input requires. This single-journal check neither reconstructs that relation nor verifies selected outputs.

:::theorem "iets-transitive-members" (parent := "evaluator-backend") (uses := "iets-required-job-paths, iets-live-inventory-capture") (lean := "Hydra.Evaluator.IetsInventoryJournal.Sealed.requireClosure, Hydra.Evaluator.IetsInventoryJournal.Sealed.requireClosure_cited")
Supply a root and a finite table of direct members for one producer and slice. Give each target one row, including an empty row for each leaf. The check requires the root and every listed member to have a row. It checks {bpref "iets-required-job-paths"}[positive reports] for the whole table. If each row includes every actual direct dependency of its target, every job reachable from the root has a positive citation in that same replay.
:::

:::proof "iets-transitive-members"
The root has a row. Each step follows an edge accounted for by that row to a member with its own row. Induction over finite paths covers cycles without recursively expanding the table.

In `IetsInventoryLive.lean`, stock Nix reads literal constituent lists from the same self-contained expression passed to the pinned mixed collector. Both run with pure evaluation and import from derivation disabled. The fixture uses top-level lowercase names, a single declared `out` and one unpartitioned traversal. It rejects a glob and a nested attribute set. It compares the derivation and output paths at every declared name.

In both runs, `top` names `mid` and all three named jobs agree. Changing only the member of `mid` from `leaf` to `absent` leaves the direct check successful. The transitive check rejects the missing member. SQLite replay still returns the exact bytes and ordinal of the `leaf` report read before sealing. Substituting the other expression’s command binding also fails.

At `4e95558da`, `nix build -L --no-link .#checks.x86_64-linux.iets-inventory-journal` passed with the patched Iets collector, stock Nix 2.35.6 and SQLite. It rejected a missing dependency row and duplicate rows. A table falsely declaring `mid` a leaf still passed. The caller must independently establish the complete dependency table for the authenticated expression, collector and evaluation context. The fixture establishes no general interpretation of aggregate syntax or cross-slice agreement.
:::

:::theorem "iets-controlled-members" (parent := "evaluator-backend") (uses := "iets-transitive-members, iets-controlled-inventory-launch") (lean := "Hydra.Evaluator.IetsInventoryProfile.Manifest.Declared, Hydra.Evaluator.IetsInventoryProfile.Manifest.declarations, Hydra.Evaluator.IetsInventoryProfile.Manifest.encode, Hydra.Evaluator.IetsInventoryProfile.Manifest.prepare, Hydra.Evaluator.IetsInventoryProfile.Manifest.requirements, Hydra.Evaluator.IetsInventoryProfile.Manifest.check, Hydra.Evaluator.IetsInventoryProfile.Manifest.check_cited")
For a single direct {bpref "iets-controlled-inventory-launch"}[controlled partition], pin a stock Nix manifest before Start. On successful comparison, the reopened bytes equal that pin. They bind the producer, attempt, operation-qualified profile, partition, stock tool and selected name. The selected positive cites its physical journal row and matches the manifest’s derivation and `out` path. The {bpref "iets-transitive-members"}[dependency check] covers the listed members without selecting them for realization.
:::

:::proof "iets-controlled-members"
`IetsControlledInventory.py` and `IetsContext.lean` exercise the direct profile service. Preparation reads the verified expression, supplies it as a separate argument to stock `nix-instantiate` and uses the controlled working directory and environment with pure evaluation and IFD disabled. This profile accepts top-level derivations with one output named `out`. Job names and evaluated constituent names must be context-free strings matching `[a-z]+`. Glob mode, derivation-valued members and an unavailable stock executable yield no manifest.

The fixture creates a fresh file, pins its bytes and checks that the journal is still unknown. After Start, it reopens SQLite and compares the physical rows against the earlier file. Two sources have identical declared outputs. One replaces the transitive member `leaf` with `absent`. Both the new manifest and a substitution of the first manifest fail on this second replay. A retry still exposes the original aggregate positive. Changing the operation or the retained bytes also fails.

The caller serializes preparation and Start, preserves the original pin and authenticates the stock tool and its agreement with the collector on these inputs. File creation and flushing do not establish survival of power loss. This opt-in comparison supplies no default managed or sharded policy.
:::

:::theorem "iets-controlled-discovery" (parent := "evaluator-backend") (uses := "iets-controlled-members, iets-cited-discovery, iets-transitive-members") (lean := "Hydra.Evaluator.IetsInventoryJournal.Sealed.requireClosure_listed, Hydra.Evaluator.IetsInventoryProfile.Manifest.entries, Hydra.Evaluator.IetsInventoryProfile.Manifest.Declared.job, Hydra.Evaluator.IetsInventoryProfile.Manifest.check_members, Hydra.Evaluator.IetsInventoryProfile.Manifest.check_discovery")
For a single controlled partition, choose a root, a finite request and the actual direct dependency relation independently of the collector. Each requested path must be reachable from the root, possibly in zero steps. Decode the stock declarations from the protected pre-Start pin. Assume they include every direct dependency of each listed job and give the actual derivation and single `out` path at requested names for this input.

A successful manifest check gives one completed projection of the reopened journal. Every declared name has a positive at its indexed physical ordinal with the stock derivation and output. The same projection covers the request and agrees with the actual job tree there. Each requested job has both a stock declaration and a citation to the producer, ordinal and original bytes that decode to that job.
:::

:::proof "iets-controlled-discovery"
Decode the earlier pin and use the byte comparison to identify the checked declarations. Induct on dependency paths to find a declaration for every requested name. The member check identifies its exact report. The two fields compared with stock Nix determine the entire job observation. This gives pointwise agreement and hence {bpref "iets-cited-discovery"}[finite coverage].

`IetsContext.lean` checks the expected direct edges before Start. After reopening SQLite it reads every declared positive at the collector’s ordinal and compares the bytes. Swapping the distinct derivation and output pairs of `mid` and `leaf` fails even with a matching replacement pin. Changing the source to name `absent` preserves all three reported jobs. Both authentic manifests fail on this replay. Rebinding the first table to the second invocation succeeds if the caller also replaces the pin. The caller must therefore preserve the independently established table.

The comparison relies on authenticated tools, the same effective input for both traversals and the original journal authority. A failed terminal prevents projection. A diagnostic at a required name or a missing required report prevents success even when its parent was reported.
:::

:::theorem "iets-discovery-refinement" (parent := "evaluator-backend") (uses := "iets-report-stream, iets-positive-discovery-refinement, absence-requires-coverage, iets-required-job-paths, iets-transitive-members, iets-controlled-members, iets-controlled-inventory-launch, iets-controlled-discovery") (tags := "open-obligation")
*Open obligation.* Establish discovery coverage for the actual snapshot and context despite traversal errors, late failure or aggregate-only reporting. A journal prefix and terminal count alone cannot establish coverage.
:::

:::proof "iets-discovery-refinement" (uses := "report-table-refinement, accepted-report-preservation")
*Proof plan.* Map stream events to table offers and termination. Beyond the {bpref "iets-controlled-discovery"}[controlled finite request], establish that the physical collector and replay supply the common input and faithful slices required by {bpref "iets-cited-discovery"}[finite agreement]. Justify which names the caller needs, including any aggregate members, independently of which names appeared.
:::

:::definition "derivation-json-observations" (parent := "evaluator-backend") (lean := "Hydra.Evaluator.DerivationJson.decode, Hydra.Evaluator.DerivationJson.parse, Hydra.Evaluator.DerivationJson.Document.find?, Hydra.Evaluator.DerivationJson.Output.path?")
The version 4 decoder preserves store basenames, output forms, source dependencies and requested outputs throughout nested input derivations. Literal paths require explicit declarations.
:::

:::theorem "iets-derivation-correspondence" (parent := "evaluator-backend") (uses := "iets-positive-discovery-refinement, derivation-json-observations") (lean := "Hydra.Controller.PositiveDiscovery.Citation.queryDerivation, Hydra.Agent.observeDerivation, Hydra.Evaluator.DerivationEvidence.Request, Hydra.Evaluator.DerivationEvidence.Request.unique, Hydra.Evaluator.DerivationEvidence.Request.agrees_iff, Hydra.Evaluator.DerivationEvidence.Observation, Hydra.Evaluator.DerivationEvidence.Observation.uniqueEntry, Hydra.Evaluator.DerivationEvidence.Observation.uniqueOutput, Hydra.Evaluator.DerivationEvidence.Observation.literal_path_eq, Hydra.Evaluator.Outputs.named, Hydra.Evaluator.Outputs.agrees, Hydra.Evaluator.Outputs.agrees_iff")
For one accepted job output, the Nix client queries the reported derivation in the declared store namespace. A checked request has one declaration of the selected name. A successful version 4 observation identifies exactly one matching graph entry and one declaration there. A candidate path agrees with the request precisely when it matches any supplied literal. A floating output still needs a realization to learn its path. The client must see the producer’s original derivation object or an identical copy.
[iets command reference](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/docs/reference/commands.md) [Derivation JSON](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/api/drvshow.rs)
:::

The typed report can repeat a name, for example with one literal and one unresolved path. Both orders fail. Different names can share the same path. The {bpref "retained-output-path"}[display check] uses the same agreement rule.

## Source placement

Iets reads the root on the evaluator host. The worker can {bpref "evaluator-input-staging"}[stage it before launch]. The {ref "verification"}[Nixpkgs VM] stages two fixed-output snapshots by revision and hash. Each classic `eval-jobs` capture binds its source and selection. The guest supplies path and revision metadata to `pkgs/top-level/release.nix` and selects two native package jobs and the tarball.

* `eval-jobs --flake` — supply a local root and complete matching lock. Local `git+file:` at an explicit revision also works. Iets can fetch locked remote dependencies after opening the root. [Root and lock rules](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/docs/reference/flakes.md#L11-L74) [Command mode selection](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/cli/jobs.rs#L274-L301)

* `--eval-store daemon` (default) — selects the instantiation and supported import-from-derivation endpoint. Even a remote endpoint leaves evaluation in Iets. Instantiation registers the derivation and input closure before reporting. `--gc-roots-dir` installs roots. The fixture uses the guest daemon, separate roots per attempt and disables import from derivation. Another store can build after {bpref "nix-derivation-handoff"}[handoff]. [Evaluation defaults](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/cli/jobs.rs#L93-L154) [Import-from-derivation store](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/cli/jobs.rs#L302-L333) [Instantiation and roots](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/jobs/instantiate.rs#L63-L127)

## Source and compilation caches

* *Computation.* Pinned `eval-jobs` disables the tracing cache for evaluation results. Compiled IR caching defaults on. Lean preserves the caller’s settings. The release VM’s `IETS_CACHE=false` disables compute caches while preserving native source lookup. [Command implementation](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/cli/jobs.rs#L270-L286) [Cache settings](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/docs/reference/settings.md#L46-L49)

* *Locked inputs.* `iets` checks the local Nix and private input stores, then may try daemon substitution or direct fetch. Native insertion verifies the NAR hash. Revisions share private file objects. Warm index lookups assume intact payloads. [Fetch path](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/source/remote.rs#L430-L595) [Fetched inputs](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/docs/explanation/caching.md#L364-L446)

* *Refresh.* Mutable Git and forge refs use `tarball-ttl`. Git may reuse expired refs after refresh failure. An explicit revision can reuse a local commit directly. The private store separately sweeps after 30 idle days. [Git fetch and refresh](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/fetch/git.rs#L116-L303) [Forge refs](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/source/remote.rs#L1023-L1053) [Cache lifetime](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/cachefs.rs#L52-L60)

* *Configuration.* Lean sets `IETS_NIX_FALLBACK=never` and inherits other settings. Iets reads `$XDG_CONFIG_HOME/iets/iets.toml` or `~/.config/iets/iets.toml`. `--cache-dir` or `IETS_CACHE_DIR` overrides `$XDG_CACHE_HOME/iets` or `~/.cache/iets`. [Cache root](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/cachefs.rs#L90-L111) [Configuration sources](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/docs/reference/settings.md#iets-toml-files-and-order)

* *Tarmac.* The optional stock Nix plugin caches tarballs and supports `tarmac://` evaluation stores. Pinned Iets rejects that selector. Staging uses standard Nix and Iets fetches dependencies through its native cache. Prefetch still needs readable roots and retention. See {ref "candidate-nix-backends"}[backend capabilities]. [Tarmac fetch cache](https://github.com/Mic92/nix-tarmac/blob/c1ab570b5925b1bf6b682e508d5e649e9ffceff1/README.md#L7-L17) [Tarmac cache and evaluation store](https://github.com/Mic92/nix-tarmac/blob/c1ab570b5925b1bf6b682e508d5e649e9ffceff1/README.md#L54-L71)

# Journal-backed evaluation

In the release fixture, the guest captures reports while an independent controller can poll or replay unary `ReportPages.ReadPage`. Each page identifies the existing attempt’s source, reports and terminal state. Starting a static profile uses a separate call. Staged sources and derivations require independent retention. {bpref "iets-discovery-refinement"}[Correspondence] must tie attribution to actual bytes and configuration.

:::group "journal-evaluator-implementation"
Journal-backed evaluation
:::

:::definition "evaluator-journal-capture" (parent := "journal-evaluator-implementation") (uses := "durable-evaluation-journal, evaluator-report-interface") (lean := "Hydra.Evaluator.Capture.run")
Bind the input before launch. Each callback commits the next report before returning. Even a typed producer outcome cannot mask an append fault. Caller interpretation determines whether to seal. Replacement requires a fresh attempt.
:::

:::definition "sqlite-evaluation-journal" (parent := "journal-evaluator-implementation") (uses := "durable-evaluation-journal") (lean := "Hydra.Evaluator.SQLiteJournal.openJournal")
SQLite retains reports for the local database’s lifetime. One write transaction compares position or terminal count and commits an immutable record. One read transaction returns binding, ordinal rows and outcome together. Wider durability and concurrent-history correspondence remain open.
:::

:::definition "postgres-evaluation-journal" (parent := "journal-evaluator-implementation") (uses := "durable-evaluation-journal") (lean := "Hydra.Evaluator.PostgresJournal.openJournal, Hydra.Evaluator.PostgresJournal.reader")
PostgreSQL serializes producer writes on the attempt row and acknowledges commits. Reconnecting readers independently observe binding, bounded reports and terminal marker together. Writer promotion must preserve the acknowledged prefix.
:::

:::definition "postgres-protected-evaluation-journal" (parent := "journal-evaluator-implementation") (uses := "postgres-evaluation-journal") (lean := "Hydra.Evaluator.PostgresJournal.Config, Hydra.Evaluator.PostgresJournal.provision, Hydra.Evaluator.PostgresJournal.openProtected, Hydra.Evaluator.PostgresJournal.Protected.store, Hydra.Evaluator.PostgresJournal.Protected.prelaunch, Hydra.Evaluator.PostgresJournal.Protected.reader, Hydra.Evaluator.PostgresJournal.advance")
Several evaluators can share one protected PostgreSQL journal. Provisioning on a fresh schema binds a random journal identity, an explicit libpq service name and file path, epoch zero and the optional admission budget. The service file supplies the actual endpoint and credentials. Keep it under deployment control. Protect the schema and allow changes to the authority only through the administrative role.

Each mutation checks these bindings on the writer and keeps a shared lock on the authority row until commit. Peers can write distinct attempts concurrently. Begin and prelaunch compete on the attempt key. Only a fresh committed Begin permits capture. An exact retry recovers an existing binding even when that producer disappeared before emitting a report. Each read checks the bindings in the same repeatable snapshot as the source, rows and marker. The client requires an acknowledgement after commit. Recover an uncertain mutation by retrying that exact request.

Preserve all acknowledged writes and independently exclude the previous database writer before promotion. Advance the expected epoch once on the surviving history. A stale process cannot begin, append, seal or prelaunch in the new epoch. Previously started reads can still return their earlier snapshot. An epoch does not stop an external producer or distinguish an independently writable copy. Use a fresh replacement attempt for an abandoned open evaluation. If a provisioning or promotion reply is lost, inspect the protected authority row on the verified writer before distributing configuration. Never initialize a replacement history under the old identity.
:::

:::definition "iets-evaluation-journal" (parent := "journal-evaluator-implementation") (uses := "evaluator-journal-capture, iets-evaluation-backend") (lean := "Hydra.Evaluator.IetsJournal.capture, Hydra.Evaluator.IetsJournal.reader")
Parse retained JSON lines without changing source, positions or terminal count. Collected exits record success or command failure. Uncertain writes, invalid streams and process I/O faults leave attempts open. Managed outcomes require embedded attempt and full source agreement with the page. Unmanaged markers inherit its binding.
:::

## Starting a producer and recovering its binding

:::definition "grpc-evaluator-deadlines" (parent := "journal-evaluator-implementation") (lean := "Hydra.Evaluator.Grpc.Endpoint, Hydra.Evaluator.Grpc.Endpoint.callBefore")
Each unary call uses a fresh socket and one monotonic deadline for dial, HTTP/2 preface and response. Completion or expiry closes the socket, isolating retries. Timeout leaves remote effects unknown.
:::

:::definition "grpc-evaluation-start" (parent := "journal-evaluator-implementation") (uses := "evaluator-journal-capture, evaluation-start-session, grpc-evaluator-deadlines") (lean := "Hydra.Evaluator.Profiles.Service.start, Hydra.Evaluator.Grpc.Start.register, Hydra.Evaluator.Grpc.Start.startOn, Hydra.Evaluator.Grpc.Start.startBoundOn")
Unary `Start` names a configured profile, invocation and attempt. Worker configuration fixes executable, source and arguments. Bound starts reject mismatches before journal begin. Clients check profile and attempt echoes and explicit successful trailers.

First committed begin permits capture and admission. Exact repeats observe that binding. Only subsequent reads evidence reports and termination. See {bpref "evaluation-start-transport-refinement"}[start correspondence].
:::

:::theorem "evaluation-start-response" (parent := "journal-evaluator-implementation") (uses := "grpc-evaluation-start, unary-reply-observation") (lean := "Hydra.Evaluator.Grpc.Start.Legacy.Received, Hydra.Evaluator.Grpc.Start.Legacy.observed, Hydra.Evaluator.Grpc.Start.Authority.observed")
For attributed Start and StartAtAuthority, recover the sampled deadline and response when the call receives a reply. An admission requires one {bpref "unary-reply-observation"}[decoded message] with OK status and the method’s typed check. A returned failure status requires a checked envelope with no data. An invalid reply identifies either a unary decoder failure or rejection by the typed decoder. A transport error identifies a failed receive. Neither error settles whether begin committed.

The shared Prelaunch client also checks the envelope. In `EvaluatorGrpcDeadline.lean` all three clients accept a refusal without data and reject the same refusal carrying one empty message.
:::

:::theorem "legacy-start-trace" (parent := "journal-evaluator-implementation") (uses := "evaluation-start-response, evaluation-start-exchange, start-operation-correlation") (lean := "Hydra.Evaluator.Profiles.Service.attributed, Hydra.Evaluator.Grpc.Start.Legacy.Submission.Codec, Hydra.Evaluator.Grpc.Start.Legacy.checkAttributed, Hydra.Evaluator.Grpc.Start.Legacy.Submission.checked, Hydra.Evaluator.Grpc.Start.Legacy.submission_codec, Hydra.Evaluator.Grpc.Start.Legacy.Delivered, Hydra.Evaluator.Grpc.Start.Legacy.attributed, Hydra.Evaluator.Grpc.Start.Legacy.Invocation.Faithful, Hydra.Evaluator.Grpc.Start.Legacy.faithful_of_managed, Hydra.Evaluator.Grpc.Start.Legacy.accepted_input, Hydra.Evaluator.Grpc.Start.Legacy.accepted, Hydra.Evaluator.Grpc.Start.Legacy.refused, Hydra.Evaluator.Grpc.Start.Legacy.retry")
A successful attributed call requires a nonempty profile binding and a 32-byte operation token.

Before an attributed call can reach transport, the client decodes its own request and both possible local admission encodings. A failure of these checks rejects the input locally. Given exact handler correlation, attributed admission identifies the original attempt, profile, binding and registration token. The worker checks the submitted profile binding before begin. The projected exchange requires the journal begin rule, restricted for managed starts to the selected callback and input.

Matched unknown profile yields projected refusal with unchanged service world and journal. Transport failure establishes only an attempted call. If it hid a successful begin, both calls obey the rule and the journal retains that decision, matched retry success implies replay. The asynchronous trace numbers the two calls locally as zero and one.
:::

Legacy replies omit the binding. Token, attempt and profile cannot identify a physical call. Failed precondition can mean profile mismatch or journal conflict. Failure can straddle commit. Delivery, callback attribution, call identity and order, authority and history continuity remain external.

:::theorem "authority-start-trace" (parent := "journal-evaluator-implementation") (uses := "legacy-start-trace, start-operation-correlation, grpc-evaluation-start") (lean := "Hydra.Evaluator.JournalAuthority.Wire.checked_value, Hydra.Evaluator.Grpc.Start.Authority.handle, Hydra.Evaluator.Grpc.Start.Authority.issued, Hydra.Evaluator.Grpc.Start.Authority.decoded, Hydra.Evaluator.Grpc.Start.Authority.Delivered, Hydra.Evaluator.Grpc.Start.Authority.attributed, Hydra.Evaluator.Grpc.Start.Authority.submission_codec, Hydra.Evaluator.Grpc.Start.Authority.submitted_input, Hydra.Evaluator.Grpc.Start.Authority.accepted_input, Hydra.Evaluator.Grpc.Start.Authority.accepted, Hydra.Evaluator.Grpc.Start.Authority.retry")
Before sending `StartAtAuthority`, the client checks that the actual bytes decode to its authority and complete request. Every call reaching transport also passes the same request validation as Prelaunch, including a 32-byte operation token and a profile key matching the one embedded in the binding. The decoder accepts only the canonical reply bytes for the journal identity, invocation, attempt, profile, binding, operation and returned admission. Suppose the designated handler returned this call’s response body successfully. Then the handler’s authority matches and the worker applied that request with the reported result.

If the worker follows the journal begin rule, the admission yields the projected exchange. Now suppose a transport error hides a successful handler call. Retry the identical request at the same authority, possibly through another endpoint. If both calls follow the rule, the journal preserves the first decision and the retry response is paired as above, a successful retry reports `existing`. The trace confirms only the retry.
:::

In `EvaluatorGrpcDeadline.lean` an endpoint substitutes a withheld admission on a fresh connection. The identical legacy retry accepts it even after observing replay. Changing only the binding still passes the legacy check. Changing the token fails. Protected named-capacity Begin also accepts a substituted admission for its exact request. The qualified client rejects it under a different binding. A genuine retry at the reopened journal reports replay. Physical attribution and journal continuity require independent evidence.

:::theorem "managed-start-recovery" (parent := "journal-evaluator-implementation") (uses := "grpc-evaluation-start, evaluation-start-exchange, evaluation-recovery-projection, prelaunch-winner") (lean := "Hydra.Evaluator.Profiles.Service.managedAt_iff, Hydra.Evaluator.Profiles.Service.managed_admission, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.begin_sent, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Invocation.Handled.decision, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Invocation.Handled.observed, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Invocation.Handled.existing, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.accepted, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.recovered")
For a decoded charged descriptor, protected named-capacity Begin returning Start admission or error implies prior winning receipt lookup, exact dispatch check and authority-indexed adapter call. The checks can occur separately. An error leaves it unclear whether Start reached the evaluator.

Managed success checks profile binding and passes attempt, profile, executable and operation token to the callback. Exact controller-to-service correlation and callback adherence to journal begin admit the projected exchange.

If error hides a successful managed begin whose winner persists, retry the identical replacement proposal. Both lookups must name the designated successor assignment. A matched successful managed retry under the begin rule reports replay. Local session numbering leaves physical identity, order, delivery, route ownership and journal continuity external.
:::

Two pre-use journal copies can admit the same attempt under one authority name. Replay can observe a prelaunch seal. Neither admission nor replay proves producer liveness.

:::theorem "managed-start-grpc-pairing" (parent := "journal-evaluator-implementation") (uses := "authority-start-trace, managed-start-recovery") (lean := "Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Grpc.configured_response, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Grpc.Delivered, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Grpc.paired")
Given a decoded descriptor, a protected Begin returning an admission or Start error identifies the selected authority and claimant, winning grant receipt and exact dispatch. The qualified request has the descriptor’s journal source. The two reads can occur separately.

For a successful protected gRPC call, match the response to the handler invoked after the grant receipt and dispatch reads. Assume the profile is managed and its callback follows the journal begin rule. This gives the service invocation required by {bpref "managed-start-recovery"}[managed recovery].
:::

Changing only the claimant leaves the underlying Start call unchanged. The controller’s grant checks prevent that other claimant from using the same charged proposal.

:::theorem "managed-start-lost-reply" (parent := "journal-evaluator-implementation") (uses := "managed-start-grpc-pairing") (lean := "Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Grpc.LostReply, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Grpc.lost, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Grpc.replay_without_continuity")
For a protected named-capacity Begin returning a transport error, assume the decoded descriptor and the recorded grant assignment. Match the failed receive after the actual grant and dispatch reads to a successful handler response for this physical call. Under the managed callback assumption above, the handler used the requested authority label and applied the original operation. This supplies the earlier managed admission for a replayed visit, without assuming which admission the handler reported.

`EvaluatorGrpcDeadline.lean` reports a timeout both before delivery and when a successful response is withheld. The initial test callback begins the journal and appends a positive. After reopening, the deployed detached callback rejects a changed token even when the launch service is unavailable. Retrying the original call returns `existing` and the caller reads the original unsealed report. A copy made before the first Begin can return `existing` with the same source after a prelaunch stop and supply no report. Matching replies alone cannot establish history continuity or physical execution.
:::

:::theorem "managed-start-profile-edit" (parent := "journal-evaluator-implementation") (uses := "managed-start-recovery, evaluation-start-profile-edit") (lean := "Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.edit_after_queued_start")
For a decoded descriptor, pair a successful protected Start with its managed handler under the journal begin rule. At the same authority, a replacement inventory admits that reply and journal transition for this attempt exactly when the profile lookup returns the descriptor’s binding bytes. A retry still needs a working handler and delivery.
:::

:::definition "durable-evaluation-operation-attribution" (parent := "journal-evaluator-implementation") (uses := "evaluation-start-session, remote-evaluation-page-session") (lean := "Hydra.Evaluator.Profiles.journalBinding, Hydra.Evaluator.Grpc.Start.startAttributedOn, Hydra.Web.Jobsets.ProducerBinding.reportSource")
Each fresh registration draws 32 OS-random bytes. Start checks the configured profile and echoes the token on admission or exact replay. Gateway page checks require both in the journal binding. Tokenless receipts lack attribution. Assume distinct tokens and coordinate attempt numbers or partition namespaces for shared-journal progress.
:::

:::definition "durable-jobset-evaluator-adapter" (parent := "journal-evaluator-implementation") (uses := "durable-evaluation-operation-attribution, iets-report-materialization") (lean := "Hydra.Web.Jobsets.DurableEvaluator, Hydra.Web.Jobsets.DurableEvaluator.Resolver.open, Hydra.Web.Jobsets.DurableEvaluator.session, Hydra.Web.Jobsets.IetsDurableEvaluator.resolver, Hydra.Web.Jobsets.DurableEvaluator.Resolver.combine, Hydra.Web.Jobsets.IetsDurableEvaluator.bindingDescriptor, Hydra.Web.Jobsets.IetsDurableEvaluator.binding, Hydra.Evaluator.Profiles.nixEvalJobsDescriptor, Hydra.Evaluator.Profiles.Profile.nixEvalJobs, Hydra.Evaluator.Profiles.Profile.launchBinding, Hydra.Evaluator.Profiles.Service.start, Hydra.Evaluator.NixEvalJobs.backend")
New ordinary triggers use one current route. Exactly one current or retained provider must recognize a committed receipt. Launch, status and accounting share a session checking full receipt and attributed source. Recovery reconstructs the original profile and arguments and compares profile bytes.

Iets and `nix-eval-jobs` share typed jobs and diagnostics, direct or {bpref "managed-local-evaluator-join"}[managed]. An absolute executable selects `nix-eval-jobs`, excluding Iets context and inventory settings. Worker and gateway bind profile key, executable, source, arguments and descriptor including expected artifact. The gateway checks single-evaluator configuration at startup.

Unstarted recovery requires the original worker profile and authority route. Shared pools fix authority membership. Deployments must preserve executable, input and route meaning. Equal bytes cannot establish executable identity or evaluator agreement.
:::

## Staging the evaluator’s inputs

:::definition "evaluator-input-staging" (parent := "journal-evaluator-implementation") (uses := "durable-jobset-evaluator-adapter, nix-verified-artifact-transfer") (lean := "Hydra.Evaluator.InputStaging.Artifact, Hydra.Evaluator.InputStaging.Artifact.validate, Hydra.Evaluator.InputStaging.Route, Hydra.Evaluator.InputStaging.Route.stage, Hydra.Evaluator.Profiles.Profile.inputArtifact?, Hydra.Evaluator.Profiles.Profile.prepareInput, Hydra.Evaluator.Profiles.openService, Hydra.Evaluator.Profiles.Service.start, Hydra.Evaluator.ManagedIets.capture, Hydra.Evaluator.ManagedIets.Detached.execute")
Single-producer Iets and `nix-eval-jobs` profiles, direct or managed, bind one exact `/nix/store` root, SHA-256 NAR hash and positive byte size via gateway `inputArtifact` and matching worker descriptor. Worker `inputStaging` selects cache and Nix tools outside that binding.

Only a bound, token-bearing Start with fresh begin permits staging. Before launch, verify the cache closure even on warm hits, copy through Nix to the evaluator daemon and compare receiving metadata. Failure may leave files. Recorded preparation rejection has zero reports. Replay skips transfer. Retry requires another attempt.

Upgrade endpoints and helpers first because older Iets adapters can ignore the artifact. Trust cache dependencies, evaluate through the receiving daemon, maintain readability and supply other inputs. Revision resolution and discovery coverage remain separate.
:::

:::theorem "attributed-evaluation-binding-injective" (parent := "journal-evaluator-implementation") (uses := "durable-evaluation-operation-attribution") (lean := "Hydra.Evaluator.Profiles.journalBinding_attributed_eq, Hydra.Evaluator.Grpc.Start.Legacy.Submission.source_ne_of_operation_ne")
For two 32-byte operation tokens, equal attributed bindings imply equal tokens and equal profile bytes. Different valid tokens yield different journal sources even when the profile bytes also change.
:::

:::theorem "qualified-start-profile-refusal" (parent := "journal-evaluator-implementation") (uses := "evaluation-start-refusal, protected-evaluator-rpcs") (lean := "Hydra.Evaluator.Grpc.Start.Authority.StatusDelivered, Hydra.Evaluator.Grpc.Start.Authority.missing, Hydra.Evaluator.Grpc.Start.Authority.attributed, Hydra.Evaluator.Grpc.Start.Authority.refused")
Given delivery of the status from the selected handler call, a qualified Start returning `notFound` establishes matching authority name and no usable profile binding. A missing key or a failed binding calculation can cause the refusal. The handler leaves the effect state and the model journal entry unchanged. The caller session ends at `unknownProfile`.
:::

:::theorem "qualified-start-precondition" (parent := "journal-evaluator-implementation") (uses := "qualified-start-profile-refusal, evaluation-start-refusal") (lean := "Hydra.Evaluator.Profiles.Service.mismatch, Hydra.Evaluator.Grpc.Start.Authority.precondition, Hydra.Evaluator.Grpc.Start.Authority.RefusalTrace, Hydra.Evaluator.Grpc.Start.Authority.failed_precondition, Hydra.Evaluator.Grpc.Start.Authority.conflict_needs_history")
Pair the caller’s status code with this handler invocation. A `failedPrecondition` response implies one of three cases.

* A different authority label stops the handler before profile lookup. The caller cannot attribute a refusal to the requested authority.
* If the authority label matches but the configured binding differs, the handler stops before Start. The caller and evaluator traces show a binding mismatch for any prior journal entry.
* With matching authority label and binding, the service reported a conflict. Projecting that refusal requires a conflicting begin decision in the provider history. A promise about successful admissions holds even for a refused call on a proposed empty history, which cannot explain the conflict.

`EvaluatorGrpcDeadline.lean` submits the same qualified request in all three cases. Only the last reaches the managed callback. Its injected conflict supplies no journal evidence.
:::

:::theorem "qualified-start-managed-failure" (parent := "journal-evaluator-implementation") (uses := "authority-start-trace, qualified-start-precondition, attributed-evaluation-binding-injective") (lean := "Hydra.Evaluator.Profiles.Service.managed_failure, Hydra.Evaluator.Grpc.Start.Authority.unavailable, Hydra.Evaluator.Grpc.Start.Authority.retained_conflict")
Pair the qualified status with the exact handler invocation for a managed profile. An `unavailable` status then identifies a matching authority, the requested profile binding and an I/O error from the selected callback on this attempt and operation. It leaves the journal effect unknown.

For `failedPrecondition`, require the intended authority and the current profile binding to match the request. Suppose an earlier paired admission on that authority followed the begin rule and its winner survives at this attempt. Changing the token or the profile bytes changes the journal source. The selected callback returned conflict, and the retained winner justifies the projected refusal without assuming the negative decision. This also covers a retained prelaunch winner.

*Counterexample.* In `EvaluatorGrpcDeadline.lean`, a managed callback throws before begin in one run and after commit in another. Both return `unavailable`. After reopening SQLite, retry returns `admitted` in the first run and `existing` in the second. Changing only the token gives `failedPrecondition` in both. The original operation still replays.
:::

:::theorem "qualified-start-replay-origin" (parent := "journal-evaluator-implementation") (uses := "authority-start-trace, managed-start-lost-reply, prelaunch-request-identity") (lean := "Hydra.Evaluator.Grpc.Start.Authority.Retained, Hydra.Evaluator.Grpc.Start.Authority.Retained.unique, Hydra.Evaluator.Grpc.Start.Authority.existing_origin, Hydra.Evaluator.Grpc.Start.Authority.existing_unpaired")
Suppose a qualified Start reports `existing`. Pair the checked reply with that physical handler invocation and assume its decision follows Begin at the prior entry for the requested attempt. The selected managed callback returned replay for the exact attempt, profile binding and operation. The prior winner was either an ordinary producer or a prelaunch stop with that source. By {bpref "prelaunch-request-identity"}[validated request identity], any validated request retained at that same invocation and attempt agrees in every field. A fresh entry therefore rules out this pairing. Replay alone cannot establish that a producer ran.

After losing an admission reply in `EvaluatorGrpcDeadline.lean`, a real retry at the original SQLite journal returns `existing`. A test listener returns the recorded bytes without consulting a journal. The qualified client rejects a changed attempt and accepts the exact retry. A separate journal copied before Begin has the same authority label and still reports the attempt unknown. A replacement listener using that copy admits the identical request as fresh and installs the expected source.
:::

:::theorem "evaluation-start-transport-refinement" (parent := "journal-evaluator-implementation") (uses := "evaluation-start-response, legacy-start-trace, managed-start-grpc-pairing, managed-start-lost-reply, qualified-start-replay-origin, evaluation-start-page-binding, qualified-start-profile-refusal, qualified-start-precondition, qualified-start-managed-failure, start-operation-correlation, attributed-evaluation-binding-injective, protected-shard-first-page") (tags := "open-obligation")
*Open obligation.* For {bpref "legacy-start-trace"}[original Start] and {bpref "managed-start-recovery"}[managed recovery], verify physical delivery, authorization, reply correlation and a common immutable profile and journal binding across admissions, endpoints, pages and failures. For each {bpref "evaluation-start-response"}[checked response], identify the serving invocation and establish that deployed peers interpret the same bytes. Establish the pairing and prior entry for {bpref "qualified-start-replay-origin"}[managed replay]. Supply the retained history for {bpref "qualified-start-managed-failure"}[managed conflicts], justify other refusals and account for statuses from intermediaries. A timeout or callback error can hide a commit.
:::

## Reading pages and reconstructing large reports

:::definition "grpc-evaluation-journal-page" (parent := "journal-evaluator-implementation") (uses := "durable-evaluation-journal, grpc-evaluator-deadlines, sqlite-evaluation-journal") (lean := "Hydra.Evaluator.SQLiteJournal.readBounded, Hydra.Evaluator.Grpc.registerBounded, Hydra.Evaluator.Grpc.register, Hydra.Evaluator.Grpc.readPage, Hydra.Evaluator.Grpc.reader, Hydra.Transport.Grpc.unaryBody")
* Page and chunk calls require HTTP 200, one protobuf gRPC content type, one message and one successful status trailer. Budget 64 KiB beyond the reply for framing, compression and control traffic, plus the authority envelope on qualified reads.
* Pages check attempt, offset, ordinals and terminal bound. For ≤256 requested rows, exact nested protobuf sizes determine the longest prefix fitting 4 MiB with original source and terminal marker.
* In one transaction SQLite checks the expected authority or absence of enrollment and counts source, outcome and report bytes before exporting a payload prefix. Later rows cannot bypass the first that exceeds the budget. A failed query supplies no size evidence.
* On resource exhaustion, shrink the limit at the same cursor within the deadline. Oversized single reports can use ranges. Trust peers for journal provenance.
:::

:::theorem "qualified-evaluation-first-page" (parent := "journal-evaluator-implementation") (uses := "grpc-evaluation-journal-page, protected-evaluator-rpcs") (lean := "Hydra.Evaluator.Grpc.Page.First, Hydra.Evaluator.Grpc.Page.canonical, Hydra.Evaluator.Grpc.Page.Served, Hydra.Evaluator.Grpc.Page.RequestCodec, Hydra.Evaluator.Grpc.Page.ReplyCodec, Hydra.Evaluator.Grpc.Page.recorded, Hydra.Evaluator.Grpc.Page.paired, Hydra.Evaluator.Grpc.Page.omitted_fields")
* For a fixed attempt and start ordinal, if the first unary call succeeds and the qualified reader accepts, the receipt determines the exact protobuf reply payload after decompression. This excludes retries, range reconstruction and lower-level framing.
* Pair that request and reply with the qualified handler installed by `registerBounded`. Given the request and fitted reply codec round trips for this read, an accepted page preserves the validated callback page's attempt, cursor, source and terminal, with a prefix of its reports. Encoding alone can hide a rival attempt and cursor because it writes the request coordinates.
* `EvaluatorGrpcDeadline` sends limits one and two. An oversized second row leaves identical replies for distinct requests. The reader accepts the returned source, then `Remote.pollFresh` rejects it against a different expected source. The payload alone cannot identify the request. Routing, physical delivery, fidelity to one protected history and discovery coverage remain separate obligations.
:::

:::definition "grpc-evaluation-report-chunks" (parent := "journal-evaluator-implementation") (uses := "grpc-evaluation-journal-page, sqlite-evaluation-journal") (lean := "Hydra.Evaluator.Grpc.BlobHandlers, Hydra.Evaluator.Grpc.registerBlobChunks, Hydra.Evaluator.Grpc.PageWire.BlobQuery, Hydra.Evaluator.Grpc.PageWire.BlobPayload, Hydra.Evaluator.Grpc.PageWire.validateBlobPayload, Hydra.Evaluator.Grpc.readRetainedReport, Hydra.Evaluator.SQLiteJournal.reportChunks")
SQLite slices the BLOB and reads binding and terminal state in one statement. Each range carries up to 1 MiB of report data and 2 MiB of source and outcome combined. Server and reader bound the total report size independently, each defaulting to 16 MiB. The reader rounds its byte budget up to whole range positions and always allows the initial position. A qualified suffix can use a second call at the same position. Check attempt, ordinal, byte offset, total and source each time. The first range fixes the page’s terminal status. If initially sealed, every range must carry that seal. An initially open page stays open even if a seal arrives later.

Ranges share the page deadline without cursor advance or producer calls. Only complete reconstruction yields the original ordinal’s page. Semantic retries may repeat it. Assume one immutable report under the named authority.
:::

:::theorem "retained-report-chunk-reconstruction" (parent := "journal-evaluator-implementation") (uses := "durable-evaluation-journal") (lean := "Hydra.Evaluator.Journal.append_report_chunk_preserves_prefix, Hydra.Evaluator.Journal.retained_report_of_complete_prefix")
Exact successive slices preserve the retained prefix and recover the report at full length. Lengths and offsets alone cannot establish provenance.
:::

:::theorem "retained-report-chunk-reader" (parent := "journal-evaluator-implementation") (uses := "grpc-evaluation-report-chunks, retained-report-chunk-reconstruction, remote-evaluation-page-session") (lean := "Hydra.Evaluator.ReportRanges.Session.start, Hydra.Evaluator.ReportRanges.Session.accept, Hydra.Evaluator.ReportRanges.Session.finish, Hydra.Evaluator.ReportRanges.Trace, Hydra.Evaluator.ReportRanges.Supplies, Hydra.Evaluator.ReportRanges.Session.checked, Hydra.Evaluator.ReportRanges.Trace.position, Hydra.Evaluator.ReportRanges.Trace.prefix, Hydra.Evaluator.ReportRanges.Trace.first_snapshot, Hydra.Evaluator.ReportRanges.Trace.exact_page, Hydra.Evaluator.ReportRanges.Trace.accepts, Hydra.Evaluator.ReportRanges.splice_counterexample")
Starting at zero, acceptance checks authority option, attempt, ordinal and next offset. With matching source, size and slices of one retained report, each prefix agrees and completion returns that report with the first range’s source and terminal observation. Returned counts exceed the ordinal.

A prior seal requires an ordinal below its count and agreement with any returned seal. The resulting one-report page advances the cursor by one.
:::

Identical metadata can admit `[0, 1]` spliced from `[0, 0]` and `[1, 1]`.

:::theorem "retained-report-chunk-calls" (parent := "journal-evaluator-implementation") (uses := "retained-report-chunk-reader, ordered-range-session") (lean := "Hydra.Evaluator.ReportRanges.Projected, Hydra.Evaluator.ReportRanges.Trace.ranges, Hydra.Evaluator.ReportRanges.Trace.projected, Hydra.Evaluator.ReportRanges.pull_session, Hydra.Evaluator.ReportRanges.projected_splice, Hydra.Evaluator.ReportRanges.pullM, Hydra.Evaluator.ReportRanges.pullBlobM, Hydra.Evaluator.ReportRanges.map_pullBlobM, Hydra.Evaluator.ReportRanges.pullBlobM_trace, Hydra.Evaluator.ReportRanges.Returns, Hydra.Evaluator.ReportRanges.Calls, Hydra.Evaluator.ReportRanges.Calls.trace, Hydra.Evaluator.ReportRanges.pull_trace")
Successful bounded pull yields accepted ranges within budget, threading reader IO state and consecutive offsets. The {bpref "ordered-range-session"}[caller] accepts their order. Bytes concatenate to the payload. First reply fixes source and terminal observation.

This projection admits the splice above. Stopping rule, common history, wire decoding and peer identity require separate evidence.
:::

## When do separate reads describe one history?

:::theorem "retained-report-conversation" (parent := "journal-evaluator-implementation") (uses := "retained-report-chunk-calls, projected-range-session") (lean := "Hydra.Evaluator.ReportRanges.Trace.complete, Hydra.Evaluator.ReportRanges.History.Answered, Hydra.Evaluator.ReportRanges.History.conversation, Hydra.Evaluator.ReportRanges.History.pull_conversation, Hydra.Evaluator.ReportRanges.premature")
Completion requires ≥1 reply, all declaring the assembled length. Match each decoded success to a handler return at the requested offset and limits. Successful bounded pull then yields a complete conversation accepted by both projections. Independent handler IO states leave server order and byte provenance open.

A single byte of a two-byte report can satisfy one projected range exchange and the one-report page check. The reader refuses completion.
:::

:::theorem "retained-report-protected-history" (parent := "journal-evaluator-implementation") (uses := "protected-authority-promotion-history, retained-report-chunk-reader") (lean := "Hydra.Evaluator.ReportRanges.History.readChunk, Hydra.Evaluator.ReportRanges.History.Served, Hydra.Evaluator.ReportRanges.History.served_supplies, Hydra.Evaluator.ReportRanges.History.protected_page, Hydra.Evaluator.ReportRanges.History.unjustified_seal")
Protect the attempt’s source and ordinal prefix through the requested report. If each accepted slice matches some reachable applied snapshot, even across epochs, completion recovers the protected source and report.
:::

This projection omits terminal metadata. At ordinal zero, any positive count and outcome can pass. Count one can hide a second protected report.

:::theorem "retained-report-seal" (parent := "journal-evaluator-implementation") (uses := "retained-report-protected-history") (lean := "Hydra.Evaluator.ReportRanges.Trace.observed_seal, Hydra.Evaluator.ReportRanges.Trace.returned_seal, Hydra.Evaluator.ReportRanges.History.SealedRange, Hydra.Evaluator.ReportRanges.History.sealed_page")
Within one pull, all seals on accepted ranges have the same count and outcome, even across unmarked ranges. A returned seal occurred on every accepted range. Under protected history, let any range agree with a reachable applied snapshot bearing the supplied seal. Its count equals that snapshot’s full report count.

That list extends the protected prefix. The page contains the requested report and agrees with the seal if marked. Initially open pulls stay unmarked. A reader holding the seal can accept either page at the requested ordinal.
:::

:::theorem "protected-journal-pull" (parent := "journal-evaluator-implementation") (uses := "retained-report-chunk-calls, retained-report-seal") (lean := "Hydra.Evaluator.Remote.PageHistory.Snapshot, Hydra.Evaluator.Remote.PageHistory.Snapshot.terminal, Hydra.Evaluator.Remote.PageHistory.Applied, Hydra.Evaluator.ReportRanges.History.Delivered, Hydra.Evaluator.ReportRanges.History.Reads, Hydra.Evaluator.ReportRanges.History.observed_ranges, Hydra.Evaluator.ReportRanges.History.observed_seal, Hydra.Evaluator.ReportRanges.History.protected_pull, Hydra.Evaluator.ReportRanges.History.protected_session")
Protect source and rows through the requested ordinal. Match decoded chunks to journal handler successes at the requested positions and limits. Each success must use one permitted applied snapshot for both metadata and bytes.

Successful pull checks the authority echo and returns exactly the protected report. A byte-zero witness explains the whole page including seal status. Later snapshots may differ. For a sealed page every range witnesses the same count and outcome covering its snapshot.

With matching protected source, requested ordinal and no prior seal, limit one accepts the page and advances one ordinal. Both session projections admit the complete exchange.
:::

Deployment must authenticate snapshots and outcomes. Matching bytes establish neither server identity nor delivery.

:::theorem "sqlite-journal-range-reads" (parent := "journal-evaluator-implementation") (uses := "protected-journal-pull, sqlite-evaluation-journal") (lean := "Hydra.Evaluator.SQLiteJournal.Selected, Hydra.Evaluator.SQLiteJournal.Blob, Hydra.Evaluator.SQLiteJournal.TerminalFields, Hydra.Evaluator.SQLiteJournal.RangeRows, Hydra.Evaluator.SQLiteJournal.local_reads, Hydra.Evaluator.SQLiteJournal.protected_reads")
Assume each SQLite query row decodes to one permitted applied snapshot’s source, length, exact slice and open status or complete-count seal. Both local reader and protected handler then satisfy the success premise. The latter uses its opening authority.
:::

SQLite transactions, joins and BLOB slicing remain trusted. Joining only on ordinal can cross attempts.

:::theorem "unbound-start-page-budget" (parent := "journal-evaluator-implementation") (uses := "grpc-evaluation-start, grpc-evaluation-report-chunks") (lean := "Hydra.Evaluator.Grpc.PageWire.sourcePageBytes, Hydra.Evaluator.Grpc.Start.Legacy.unbound_too_large")
A legacy Start with just the profile key and attempt can select a binding much larger than the request. The handler uses the page encoder’s size calculation for the initial empty, unsealed reply. If that size exceeds the 4 MiB page limit, the decoded callback returns resource exhaustion with unchanged IO state before begin. Report ranges repeat the source and have a smaller metadata budget.

The SQLite loopback test rejects a one-byte overflow and confirms the attempt is unknown. With a smaller profile, the same request starts and returns a zero-report completed page of exactly 4 MiB. A separate open page of exactly 4 MiB still supports begin replay and reading. That open page has no room for a later seal.
:::

:::definition "grpc-evaluation-terminal-ranges" (parent := "journal-evaluator-implementation") (uses := "grpc-evaluation-report-chunks, sqlite-evaluation-journal") (lean := "Hydra.Evaluator.Journal.TerminalHeader, Hydra.Evaluator.SQLiteJournal.terminalChunks, Hydra.Evaluator.Grpc.registerBlobChunks, Hydra.Evaluator.Grpc.PageWire.validateBlobPayload, Hydra.Evaluator.ReportRanges.pull_mapError, Hydra.Evaluator.ReportRanges.pullBlobM_error_step")
At the exclusive report count a sealed page may exceed 4 MiB even with no reports left. After a single-row page exceeds its budget and byte zero of the report is absent, the reader requests unified `ReadBlobChunk` (or `ReadBlobChunkAtAuthority`) terminal slices covering the source followed by the outcome. It keeps the deadline, authority, attempt and count. Each chunk supplies at most 1 MiB. Both sides apply `reportReconstructionBytes` to the combined length. The reader checks the offset, both lengths and the stable snapshot identifier before exposing an empty sealed page. If the method is unimplemented at byte zero the original absence is returned. Missing report suffixes cannot trigger this branch. Tagging report failures by offset preserves every successful report pull and its IO endpoints.

SQLite identifies each pair by separate SHA3-256 digests of the two BLOBs. This assumes collision resistance and a trusted journal returning the identified bytes. The loopback test seals the exact-fit open page and recovers it over a connection supporting the new method. A guarded reader also recovers a 4 MiB binary outcome after reading one report. Changed snapshot identifiers and missing suffixes stop reconstruction.
:::

:::definition "grpc-evaluation-record-ranges" (parent := "journal-evaluator-implementation") (uses := "grpc-evaluation-report-chunks, grpc-evaluation-terminal-ranges") (lean := "Hydra.Evaluator.Journal.RecordBlobHeader, Hydra.Evaluator.Journal.RecordSeal, Hydra.Evaluator.SQLiteJournal.recordChunks, Hydra.Evaluator.Grpc.registerBlobChunks, Hydra.Evaluator.Grpc.PageWire.validateBlobPayload")
When the ordinary report range at byte zero returns resource exhaustion, the page reader tries `ReadBlobChunk` (or `ReadBlobChunkAtAuthority`) with record-component kind for source, report, and outcome. If the peer lacks this support the reader preserves the original refusal. All calls retain the deadline, authority, attempt and ordinal. Each component starts at byte zero, even for an empty value. Each peer bounds the report and the combined source and outcome separately by `reportReconstructionBytes`.

The reader first acquires the source, then the report. It acquires the outcome only if the initial source range observed a seal. An initially open record stays open. Once a seal appears, its disappearance or a change in count, length or identifier aborts the read. The checked range session requires contiguous slices of at most 1 MiB for each component. Each SQLite statement fingerprints the source and report separately with SHA3-256 and also fingerprints any outcome. Consistency relies on collision resistance and the trusted endpoint supplying the identified bytes.

The loopback test interrupts a 4 MiB outcome and recovers the original record from source offset zero on a fresh read. It also seals during a 4 MiB source read and confirms the returned page remains open.

The authority-qualified SQLite loopback in `EvaluatorReportChunks.lean` reads an open report just over 2 MiB as an ordinary page even when both range budgets are one byte smaller than the report. Sealing with a 2 MiB outcome forces component reads. The source and outcome together still fit the smaller budget. Either peer can refuse the report at source offset zero. With the server limit equal to the report size and one extra byte at the reader, a fresh read recovers all three components.

The same fixture switches between writable copies carrying the same authority and seal. Only the last report byte differs. The second 1 MiB report slice has identical contents, but the whole-report fingerprint differs. The component reader rejects the switch before requesting the differing tail. Ordinary report chunks lack this check. The example exercises transport of journal bytes and leaves single-history enforcement to the provider.
:::

:::definition "grpc-evaluation-open-source-ranges" (parent := "journal-evaluator-implementation") (uses := "unbound-start-page-budget, grpc-evaluation-terminal-ranges") (lean := "Hydra.Evaluator.Journal.OpenSourceHeader, Hydra.Evaluator.SQLiteJournal.openSourceChunks, Hydra.Evaluator.Grpc.registerBlobChunks, Hydra.Evaluator.Grpc.PageWire.validateBlobPayload")
At the next ordinal of an open journal, an empty page can exceed the unary limit as the decimal cursor grows. When the first report and terminal ranges both return `NOT_FOUND` at byte zero, the reader can request the open-source blob kind alone. Missing support or absence at source offset zero preserves the terminal refusal. Each request keeps the deadline, authority, attempt and ordinal. Both peers apply `reportReconstructionBytes` to the source. The reader exposes the open page only after contiguous slices agree on the total size and snapshot identifier.

Each SQLite query checks the exact ordinal and absence of a seal, and fingerprints the source with SHA3-256. Consistency assumes a trusted journal and collision resistance. An append or seal before another slice invalidates that pull. A new read can then return a row or terminal.

The `EvaluatorOpenSource.lean` loopback fixture admits a legacy profile whose open page fits exactly at ordinal 9 and exceeds 4 MiB by one byte at 10. It checks the old peer's refusal and recovers the exact source after interrupting the second slice. A separate authority-qualified journal exercises both budgets, append and seal during a read. The fixture also distinguishes unknown, expired and ahead replies.
:::

:::theorem "qualified-read-envelope" (parent := "journal-evaluator-implementation") (uses := "grpc-evaluation-report-chunks") (lean := "Hydra.Evaluator.Grpc.Qualified.received, Hydra.Evaluator.Grpc.Qualified.Served, Hydra.Evaluator.Grpc.Qualified.invoked, Hydra.Evaluator.Grpc.Qualified.PairedSlice, Hydra.Evaluator.Grpc.Qualified.PairedSlice.invocation, Hydra.Evaluator.Grpc.Qualified.DecodedBlob, Hydra.Evaluator.Grpc.Qualified.PairedBlob, Hydra.Evaluator.Grpc.Qualified.associated_blob, Hydra.Evaluator.Grpc.Qualified.refused_blob")
For any qualified journal read, a successful client call fixes the unary request and response bytes at the same endpoint, deadline and IO boundary. On the server, suppose the newly registered method succeeds on a singleton packet whose envelope decodes to the requested authority and body. Its configured label agrees and its inner handler succeeded on that body. Connecting these two observations requires matching the physical calls. For a paired slice, assume the request decodes as submitted and the encoding distinguishes validated replies. If the inner handler encoded a slice that passed the server’s checks, it agrees with the client’s validated slice.
:::

:::theorem "qualified-terminal-serving" (parent := "journal-evaluator-implementation") (uses := "qualified-read-envelope, grpc-evaluation-terminal-ranges") (lean := "Hydra.Evaluator.Grpc.TerminalRange.Decoded, Hydra.Evaluator.Grpc.TerminalRange.Paired, Hydra.Evaluator.Grpc.TerminalRange.associated, Hydra.Evaluator.Grpc.TerminalRange.completed")
Match every successful qualified terminal response to the installed handler on the same request. Assume the request decodes as submitted and that the qualified encoding distinguishes slices passing the respective checks. A successful call and decode recover the exact slice returned by the reader for this attempt, report count and offset. Both peers’ budgets cover the combined source and outcome.

For a final accepted slice, suppose the prior bytes are a prefix of the retained source followed by the outcome. The reader at that offset must return the corresponding slice and both component lengths from the same snapshot. The client then extracts the retained source and outcome exactly. Equal combined bytes alone leave the split ambiguous. The pairs `ab` with `c` and `a` with `bc` both give `abc`.
:::

:::theorem "qualified-terminal-page" (parent := "journal-evaluator-implementation") (uses := "qualified-terminal-serving, qualified-open-source-page, journal-authority-binding, retained-report-chunk-calls") (lean := "Hydra.Evaluator.Grpc.terminalPage?, Hydra.Evaluator.Grpc.TerminalRange.Slices, Hydra.Evaluator.Grpc.TerminalRange.reassembled")
Start the qualified terminal fallback at byte zero. Assume {bpref "qualified-terminal-serving"}[pairing with the registered handler]. Fix the protected source and outcome independently of the replies. For this attempt and report count, require every successful terminal callback at every offset to serve their lengths and the corresponding slice of their concatenation.

If the native loop returns a sealed page, both peers agree on the authority and both budgets cover the combined lengths. The page contains the exact source, no reports and the retained outcome at that count. Each accepted slice extends the correct prefix. The open fallback cannot supply a seal.

In `EvaluatorReportChunks.lean`, the qualified SQLite callback supplies five ranges. Moving the source boundary by one on the second range while preserving the token, total and bytes stops the reader there. Changing just the final byte under the original token and split delivers the altered outcome to the ordinary qualified reader. The {bpref "qualified-page-evidence"}[independent page check] rejects it. The caller still needs evidence that the provider served the protected bytes and that the deployed listener dispatched these requests to that handler.
:::

:::theorem "qualified-terminal-refusal" (parent := "journal-evaluator-implementation") (uses := "qualified-read-envelope, grpc-evaluation-terminal-ranges, grpc-evaluation-open-source-ranges") (lean := "Hydra.Evaluator.Grpc.TerminalRange.Refusal, Hydra.Evaluator.Grpc.TerminalRange.refused_reply, Hydra.Evaluator.Grpc.TerminalRange.first_status, Hydra.Evaluator.Grpc.TerminalRange.Interrupted, Hydra.Evaluator.Grpc.TerminalRange.interrupted")
For a bounded singleton request that decodes as submitted under the configured identity, the installed handler answers the reader’s `absent` with `NOT_FOUND`, `tooLarge` with `RESOURCE_EXHAUSTED` and an IO exception with `UNAVAILABLE`. Each response has an empty payload. A returned chunk that fails validation takes a separate path.

At offset zero, suppose the request body fits and the qualified unary call returns a status error. The client continues with the open-source read on `NOT_FOUND`, restores the preceding refusal on `UNIMPLEMENTED` and propagates every other status unchanged. If the preceding refusal was `NOT_FOUND`, a peer lacking the terminal method can therefore yield that status without invoking any terminal reader. Matching a status to the callback that produced it requires separate evidence of delivery.

After a nonempty prefix, suppose each terminal slice decoded successfully, passed the session checks and left the combined source and outcome incomplete. The split stays fixed. The next call uses the accepted byte count and preceding IO state, with the same endpoint, deadline, authority, attempt and report count. If the next request at a positive offset fits and the qualified unary call returns an error within the loop’s call budget, the terminal reader returns that exact error and final IO state. This includes transport errors, `NOT_FOUND` and `UNIMPLEMENTED`. Decoding a malformed successful reply is a separate case.

In `EvaluatorReportChunks.lean`, after one accepted terminal slice, a missing suffix returns `NOT_FOUND`, a reader exception returns `UNAVAILABLE` and a changed snapshot fails validation. Each test observes two terminal reader calls and zero calls to the open-source reader. Checking only `NOT_FOUND` could miss a second refusal from the open-source method.
:::

:::theorem "qualified-terminal-route" (parent := "journal-evaluator-implementation") (uses := "native-evaluation-range-fallback, qualified-terminal-page, qualified-terminal-refusal, protected-evaluator-rpcs") (lean := "Hydra.Evaluator.Grpc.Fallback.terminal_linked, Hydra.Evaluator.Grpc.Fallback.readerError, Hydra.Evaluator.Grpc.Fallback.terminal_failed, Hydra.Evaluator.Grpc.TerminalRange.readPage, Hydra.Evaluator.Grpc.TerminalRange.readPage_interrupted")
Suppose a qualified reader starts with a valid limit and observes `RESOURCE_EXHAUSTED` as it halves the page limit down to one. A report pull returning `NOT_FOUND` at byte zero selects the terminal method at that ordinal. The reader keeps its endpoint, authority, deadline and reconstruction budget. A status alone cannot establish what the journal retains.

Under {bpref "qualified-terminal-page"}[handler pairing and protected slice fidelity], a sealed terminal response reaches the original `readerAtAuthority` call as an empty page with the retained source, count and outcome. If a later terminal call instead fails under {bpref "qualified-terminal-refusal"}[the interruption conditions], that call’s final IO state ends the read. Transport errors propagate unchanged. Other failures become user errors carrying the read failure message.

In `EvaluatorReportChunks.lean`, SQLite refuses page limits 5, 2 and 1, reports absence at byte zero and serves five terminal slices for the same attempt and ordinal. A separate callback reports absence on the second terminal slice. The public read fails with that status message without trying an open page.
:::

:::theorem "qualified-record-serving" (parent := "journal-evaluator-implementation") (uses := "qualified-read-envelope, grpc-evaluation-record-ranges") (lean := "Hydra.Evaluator.Grpc.RecordRange.Decoded, Hydra.Evaluator.Grpc.RecordRange.Paired, Hydra.Evaluator.Grpc.RecordRange.Fits, Hydra.Evaluator.Grpc.RecordRange.associated")
For one report ordinal, select the source, report or outcome and a byte offset in that component. Assume each successful qualified response matches the installed callback on that request, the request decodes as submitted and the encoding distinguishes validated replies. A successful client call and decode then recover the exact slice returned by the reader for the same attempt, ordinal, field and offset, with the full chunk limit and the server’s budget.

Each peer checks two bounds independently. The report must fit, and the source plus any observed outcome must fit. With a two-byte budget, a two-byte report, one-byte source and one-byte outcome can pass both checks. Even if source and outcome carry identical bytes, an outcome slice cannot answer a source request.

The theorem covers one decoded call. Reassembling components still requires consistent source and report identity across reads, agreement on observed seals and evidence that the bytes came from the retained journal.
:::

:::theorem "qualified-open-source-serving" (parent := "journal-evaluator-implementation") (uses := "qualified-read-envelope, grpc-evaluation-open-source-ranges") (lean := "Hydra.Evaluator.Grpc.OpenSource.Decoded, Hydra.Evaluator.Grpc.OpenSource.Paired, Hydra.Evaluator.Grpc.OpenSource.associated")
Consider one qualified source slice at the length of the prefix already received. A successful client call and decode give the exact unary response bytes for the requested authority, endpoint and deadline. Match each successful unary response to the registered handler on the same singleton request. Assume that the request decodes as submitted and that two slices passing their respective checks cannot share this qualified encoding unless they agree.

If the session accepts the slice, its echo and the handler’s configured label both match the requested authority. The reader returned this exact slice for the same attempt, next ordinal and offset, with the full chunk limit and the server’s budget. Both peers’ budgets cover the advertised source size. The next offset is the smaller of that size and the prior offset plus the chunk limit.

This proves one accepted step. Physical pairing, codec fidelity, peer authentication and a common journal snapshot across calls remain separate obligations.
:::

:::theorem "qualified-open-source-page" (parent := "journal-evaluator-implementation") (uses := "qualified-open-source-serving") (lean := "Hydra.Evaluator.Grpc.OpenSource.fragment, Hydra.Evaluator.Grpc.OpenSource.readOpenSource_page, Hydra.Evaluator.Grpc.OpenSource.refused, Hydra.Evaluator.Grpc.OpenSource.Slices, Hydra.Evaluator.Grpc.OpenSource.reconstructed")
A successful qualified open-source fallback starts at byte zero and consumes at least one response, even for an empty source. The actual loop keeps the endpoint, deadline, attempt, next ordinal and authority fixed. Each accepted prefix determines the next byte offset and the next call starts in the previous call’s final IO state. Every slice must supply exactly the smaller of the chunk limit and the remaining size. A refusal at any such call rules out a successful continuation.

Under the unary pairing and codec premises of {bpref "qualified-open-source-serving"}[one open source slice], the initial server callback identifies the snapshot and both budgets cover its advertised length. Later accepted calls retain that identifier. If all slices returned for this attempt and ordinal under the identifier reflect one protected source, reconstruction returns exactly its bytes, the requested next ordinal, no report rows and no seal.

Matching labels and lengths alone allow a changed suffix of the same size. Establish the retained bytes and the open frontier at the provider. The proof starts at the fallback call and assumes neither continued openness after the read nor successful completion of a future retry.
:::

:::theorem "sqlite-open-source-slices" (parent := "journal-evaluator-implementation") (uses := "sqlite-journal-range-reads, qualified-open-source-page") (lean := "Hydra.Evaluator.SQLiteJournal.OpenSelected, Hydra.Evaluator.SQLiteJournal.OpenRows, Hydra.Evaluator.SQLiteJournal.protected_open_slice")
Assume each successful data row of the guarded SQLite query comes from an applied snapshot of this attempt, open at exactly the requested next ordinal. Its size field and decoded BLOB slice must describe that snapshot’s source. If the protected log already starts with the source, each successful open-source callback returns its exact size and requested bytes. The snapshots can come from different epochs. This supplies the slice premise of {bpref "qualified-open-source-page"}[whole page reconstruction] without inferring byte equality from a fingerprint.

In `EvaluatorOpenSource.lean` a test callback changes just the final source byte while retaining the snapshot identifier and size. The range checks accept the altered page. A cursor bound to the original source rejects it. The storage premise still requires a continuous history, faithful SQLite selection and decoding, and the link to the actual serving callback.
:::

:::theorem "sqlite-record-component-slices" (parent := "journal-evaluator-implementation") (uses := "sqlite-journal-range-reads") (lean := "Hydra.Evaluator.SQLiteJournal.RecordSelected, Hydra.Evaluator.SQLiteJournal.RecordEnding, Hydra.Evaluator.SQLiteJournal.recordValue, Hydra.Evaluator.SQLiteJournal.RecordRows, Hydra.Evaluator.SQLiteJournal.record_slice")
Assume each data row of the SQLite component query describes one admissible snapshot of the requested attempt. The raw lengths, hexadecimal fields and fingerprints must describe that snapshot’s source, report at the requested ordinal and optional outcome. Under this premise a successful callback returns the requested field and byte interval from that row. Its seal, when present, carries the snapshot’s report count and the size and fingerprint of its outcome. An open row cannot supply an outcome slice.

In `EvaluatorReportChunks.lean`, two writable copies share the journal identity, source and both reports. Sealing them with different outcomes of equal length preserves the record fingerprint and changes the outcome fingerprint. The qualified reader refuses a switch to the copy just for the outcome. A fresh read against the original journal completes. Protecting the journal across calls still requires a common history.
:::

:::definition "postgres-journal-range-reads" (parent := "journal-evaluator-implementation") (uses := "postgres-protected-evaluation-journal") (lean := "Hydra.Evaluator.PostgresJournal.Protected.readBounded, Hydra.Evaluator.PostgresJournal.Protected.reportChunks, Hydra.Evaluator.PostgresJournal.Protected.recordChunks, Hydra.Evaluator.PostgresJournal.Protected.terminalChunks, Hydra.Evaluator.PostgresJournal.Protected.openSourceChunks")
Each PostgreSQL callback checks the configured journal and epoch in the repeatable read snapshot serving that request. A page accounts for the source and any outcome once. The query limits the ordered suffix before summing report lengths and returns the ordinals of omitted rows. The reader checks the requested count against the committed frontier and requires consecutive ordinals. This journal has no pruning operation. A gap in the requested committed rows fails the read.

An oversized first report or oversized metadata refuses the page. The report range method can refuse the metadata separately. Component ranges give the report and the combined source and outcome separate allowances. The open and sealed end methods require the exact current count and the matching seal state. PostgreSQL uses SHA-256 labels for the source, report and outcome. Only label stability within the selected adapter is required. Neither matching labels nor the application epoch identifies an independent physical copy.
:::

:::theorem "postgres-journal-range-progress" (parent := "journal-evaluator-implementation") (uses := "postgres-journal-range-reads") (lean := "Hydra.Evaluator.PostgresJournal.Protected.fits, Hydra.Evaluator.PostgresJournal.Protected.fits_cursor, Hydra.Evaluator.PostgresJournal.Protected.terminal_prefix")
For a positive range limit the checked payload advances the byte offset by the smaller of that limit and the remaining size. Only an exact end permits an empty reply. Assume PostgreSQL returns the indicated source and outcome slices from the same values as the earlier prefix. Concatenating just those slices extends that prefix of the combined terminal bytes, including a range across the split. Faithful query execution and decoding, immutable history across calls and physical writer exclusion remain deployment obligations.

In `PostgresEvaluationRanges.lean` the PostgreSQL and SQLite readers face the same binary rows, budget boundaries and absent, empty and split ranges. A qualified gRPC listener loses a report suffix after serving its first MiB. Stop that listener and advance the epoch on the same database. The old handle fails. A separately opened listener restarts at source byte zero and the original ordinal. The {bpref "qualified-page-evidence"}[independent page check] confirms the report and outcome before the cursor advances. The fixture also removes an omitted row from a committed prefix and requires an error from both the bounded page and the report range.
:::

:::theorem "postgres-terminal-delivery" (parent := "journal-evaluator-implementation") (uses := "postgres-journal-range-progress, qualified-terminal-route, qualified-page-evidence") (lean := "Hydra.Evaluator.Grpc.TerminalRange.Postgres.Rows, Hydra.Evaluator.Grpc.TerminalRange.Postgres.slices, Hydra.Evaluator.Grpc.TerminalRange.Postgres.readPage")
Assume each four-field result of the guarded query gives the lengths of the same retained source and outcome and its decoded payload joins the two requested SQL substrings. The PostgreSQL callback then supplies exactly the combined interval for every successful terminal chunk. After page exhaustion and a missing report at byte zero, pair the qualified terminal calls with this callback under the handle’s authority. A sealed result then identifies that authority and recovers the exact source, report count and outcome within both budgets. The proof uses no fingerprint uniqueness assumption.

In `PostgresEvaluationRanges.lean` a zero-report seal exceeds the ordinary page budget by one byte. The first range finishes its database read before the fixture advances the epoch on the same database. The live listener returns that range and fails the next with `UNAVAILABLE`. A new listener starts at byte zero and serves five ranges. Its second range crosses the source boundary. The independent page check requires the original binary source and outcome before the cursor completes. Physical writer exclusion and continuity across snapshots remain explicit assumptions.
:::

:::theorem "postgres-open-source-delivery" (parent := "journal-evaluator-implementation") (uses := "postgres-journal-range-reads, protected-journal-prefixes, qualified-open-source-page, qualified-terminal-route, qualified-page-evidence") (lean := "Hydra.Evaluator.Grpc.OpenSource.Postgres.RowAt, Hydra.Evaluator.Grpc.OpenSource.Postgres.Rows, Hydra.Evaluator.Grpc.OpenSource.Postgres.observed, Hydra.Evaluator.Grpc.OpenSource.Postgres.slices, Hydra.Evaluator.Grpc.OpenSource.Postgres.after_seal, Hydra.Evaluator.Grpc.OpenSource.Postgres.readPage")
For each request, assume its guarded three-field PostgreSQL result describes an eligible open snapshot of this attempt at the requested count. Its source must fit the adapter’s byte bound and its decoded size and SQL substring must be faithful. The accepted offset fits that source, so capping the SQL arguments preserves the exact interval. Given the {bpref "protected-journal-prefixes"}[protected writes] at the same cut, even different snapshots yield slices of the original source. The single-request law rules out a successful open slice above a protected seal. An earlier snapshot can still supply a response. Reconstruction requires the premise for every open query above a common cut.

After page exhaustion, report and terminal misses at byte zero select the open method under the same deadline. Pair the accepted calls with the protected callback. A successful pull gives the public reader the exact source, requested next ordinal, no new reports and no seal within both budgets. It witnesses an eligible open snapshot extending the acknowledged reports. It cannot establish continued openness after that observation.

In `PostgresEvaluationRanges.lean` a direct journal write seeds a source one byte over the ordinary page budget. A qualified poll reads five open ranges. During a second poll a separate handle seals the attempt after the first range lookup. The next range returns `NOT_FOUND` and the poll fails. A fresh poll from the unchanged cursor reads the sealed page from terminal byte zero. The {bpref "qualified-page-evidence"}[independent page check] compares both successful pages against the fixture bytes. This exercises storage and transport without assuming a Start profile admits such a binding.
:::

:::theorem "grpc-evaluation-record-admission" (parent := "journal-evaluator-implementation") (uses := "qualified-record-serving, managed-restart-producer") (lean := "Hydra.Evaluator.SQLiteJournal.checkAdmission, Hydra.Evaluator.SQLiteJournal.withAdmission, Hydra.Evaluator.SQLiteJournal.prelaunchWithAdmission, Hydra.Evaluator.SQLiteJournal.admit_of_le, Hydra.Evaluator.SQLiteJournal.refuse, Hydra.Evaluator.Grpc.RecordRange.compatible, Hydra.Evaluator.Grpc.RecordRange.Pull.stored, Hydra.Evaluator.Grpc.RecordRange.Pull.reconstructed")
An evaluator can promise replay to range-capable readers by setting `reportAdmissionBytes` no higher than each peer’s `reportReconstructionBytes`. The server checks its own budget and retained history before listening. Operators must check the reader routes and fence incompatible writers, including detached captures, before changing that promise. Omitting the setting preserves unrestricted local admission. A reader with a smaller budget can still read ordinary pages.

Each report and the combined source and outcome have separate allowances of that size. The guard calls the original operation within budget and raises an error before mutation above budget. A refused append or seal can leave an earlier begin and prefix open. SQLite checks the immutable source length before sealing and rechecks raw page sizes before wire sizing. For an admitted component the reader’s range count covers its length. This gives no deadline guarantee.

For each completed component trace assume {bpref "qualified-record-serving"}[paired calls] and slices from the same retained snapshot. The first decoded chunk comes from a server callback at offset zero and fits both budgets. The reconstructed bytes equal the stored component. The page contains that binding and one report, with an outcome only for a marker on the first source slice.

`EvaluatorReportChunks.lean` checks refused writes and replay at three bytes, an incompatible restart, empty components, a malformed refusal carrying data and a 16,777,267-byte admitted diagnostic recovered in 17 ranges.
:::

:::theorem "native-record-range-calls" (parent := "journal-evaluator-implementation") (uses := "grpc-evaluation-record-admission") (lean := "Hydra.Evaluator.Grpc.RecordHeader.advance, Hydra.Evaluator.Grpc.RecordRange.Route, Hydra.Evaluator.Grpc.RecordRange.Step, Hydra.Evaluator.Grpc.RecordRange.Component, Hydra.Evaluator.Grpc.RecordRange.component_calls, Hydra.Evaluator.Grpc.RecordRange.Calls, Hydra.Evaluator.Grpc.RecordRange.Agrees, Hydra.Evaluator.Grpc.RecordRange.Calls.agree, Hydra.Evaluator.Grpc.RecordRange.calls, Hydra.Evaluator.Grpc.RecordRange.Pull.reconstructed")
A successful native record fallback on either the legacy or authority route reads the source and report in order. Each component starts at byte zero. Every call uses the accepted prefix length and the preceding call’s final IO state. The endpoint, deadline, authority choice, attempt, ordinal and budget stay fixed. Even an empty component requires a reply.

All decoded ranges agree on source size, report size and record snapshot. Once any range carries a seal, every later range carries the same count, outcome size and outcome snapshot. Only a seal on the first source range triggers outcome reads and appears on the page. In `EvaluatorReportChunks.lean` a seal first appears on a full report range. Both routes reject a final byte that drops the seal or changes any one of its fields. A consistent final byte completes the report and leaves the page open.

For a qualified read, these calls supply the component traces in {bpref "grpc-evaluation-record-admission"}[bounded reconstruction]. Under the pairing, codec and stored slice premises, the page contains exactly the retained source and report. If sealed initially, it contains the count from the first source callback and the retained outcome. Matching identifiers alone cannot rule out a provider substituting different bytes of the same length.
:::

:::theorem "native-record-origin" (parent := "journal-evaluator-implementation") (uses := "native-record-range-calls, qualified-record-serving") (lean := "Hydra.Evaluator.ReportRanges.Origin.Faithful, Hydra.Evaluator.ReportRanges.Origin.together, Hydra.Evaluator.ReportRanges.Origin.shared_label, Hydra.Evaluator.Grpc.RecordRange.FromValue, Hydra.Evaluator.Grpc.RecordRange.Calls.retained, Hydra.Evaluator.Grpc.RecordRange.Pull.Callback, Hydra.Evaluator.Grpc.RecordRange.Calls.callbacks, Hydra.Evaluator.Grpc.RecordRange.Captured, Hydra.Evaluator.Grpc.RecordRange.Pull.applied_page")
A label can identify a value across observations when each observation comes from a possible origin with that label and the label distinguishes those origins. Distinct values can truthfully share a label that fails this test.

For the {bpref "native-record-range-calls"}[native record fallback] on either route, require each decoded piece to give the length and slice of its actual origin. Require the record identity to distinguish the possible source and report pairs, and the count and outcome identity together to distinguish the possible terminals. The page recovers one such pair and, if sealed initially, one such terminal. Separate membership alone does not establish that all three values coexisted.

For a successful qualified fallback, also require {bpref "qualified-record-serving"}[paired unary calls]. Every matching callback must reflect one applied observation of this protected attempt and ordinal, including its terminal status. The observations may differ across calls. The page recovers an applied observation matching the first source callback, including its open or sealed status.
:::

:::proof "native-record-origin"
The checked headers keep the first record identity and preserve any observed seal. Apply identity separation to the individual witnesses and reconstruct each component by its accepted prefix. On the qualified route, match each call to a registered callback result at the requested field and offset within both budgets. Use the first source callback to identify the joint observation. A matching result alone cannot establish physical timing or causal attribution.

SQLite computes separate SHA3-256 fingerprints of source and report and a further fingerprint for a sealed outcome. Distinguishing the possible values and faithfully serving their bytes remain assumptions. The client compares the advertised identities. A callback can reuse the original identity while substituting an equal-length suffix. The ordinary report ranges in `EvaluatorReportChunks.lean` have no record fingerprint and the authority echo alone admits a mixed report.
:::

:::theorem "qualified-record-resume" (parent := "journal-evaluator-implementation") (uses := "native-record-origin, native-evaluation-range-fallback, protected-journal-prefixes") (lean := "Hydra.Evaluator.Grpc.Fallback.record_linked, Hydra.Evaluator.Grpc.RecordRange.Pull.Protected, Hydra.Evaluator.Grpc.RecordRange.Pull.covered_page")
Start with a valid page limit. Suppose each page request returns `RESOURCE_EXHAUSTED` as the reader halves the limit down to one and the report request at byte zero also returns `RESOURCE_EXHAUSTED`. A successful component read on that call supplies the result of the qualified reader at the original limit, with the same deadline, attempt, ordinal and byte budget.

Pair the component calls with their callbacks. Require truthful captures of the requested ordinal from snapshots covered at one protected cut. The returned page then satisfies the storage premise for a successful poll in {bpref "protected-journal-prefixes"}[journal replay]. The resumed prefix and any previously retained marker still need protection at that cut.
:::

:::proof "qualified-record-resume"
The binding occupies position zero in the protected log. Report $n$ occupies position $n+1$. A seal at count $k$ occupies position $k+1$. These positions determine the source, report and outcome at a given count, so the identity separation required by {bpref "native-record-origin"}[record reconstruction] follows on these protected observations. Only the first source slice can contribute a marker to the page.
:::

In `EvaluatorReportChunks.lean` an ordinary page carries a seal for two rows. The fixture forces both refusals at ordinal one. SQLite component reads from the original journal recover the second row and outcome. An open writable copy with the same authority supplies a different second row. The poller accepts it and exposes the original outcome. Once the copy seals with a different outcome, the same resumed poll rejects the conflict.

:::theorem "qualified-record-retry" (parent := "journal-evaluator-implementation") (uses := "qualified-record-resume, protected-journal-prefixes") (lean := "Hydra.Evaluator.Grpc.Fallback.outcome_interrupted, Hydra.Evaluator.Grpc.RecordRange.Pull.retry_complete")
Suppose a qualified read reaches the component fallback after the page and report refusals. The first source slice carries a seal. Even after reading the entire report, an error from the outcome component fails the whole read. An active poll propagates the IO error without returning a new cursor.

After an intervening IO action starting at the failed poll’s final state, a fresh poll uses the same cursor, route and limit. Suppose it takes the component fallback again and completes. Under the callback and capture premises of {bpref "qualified-record-resume"}[record replay], protect the starting prefix and any earlier marker at the same cut. The complete list of received reports and the outcome then agree with a snapshot served from that protected history. This requires truthful outcome bytes even when all advertised identities match.
:::

In `EvaluatorReportChunks.lean` three loopback polls start at ordinal zero without a prior marker. The SQLite callback raises an error on the second MiB of the outcome, producing `UNAVAILABLE`. On the next poll it changes only the terminal fingerprint on that slice. The reader rejects the change. A third poll recovers the original report and outcome. Each poll starts again at source byte zero on one retained attempt. These are fresh reads without a new evaluator invocation.

:::theorem "qualified-page-evidence" (parent := "journal-evaluator-implementation") (uses := "runtime-page-delivery") (lean := "Hydra.Evaluator.Journal.Page.evidence, Hydra.Evaluator.JournalAuthority.Reader.verifyPage, Hydra.Evaluator.Remote.Poll.evidence_id, Hydra.Evaluator.Remote.Poll.Payload, Hydra.Evaluator.Remote.Poll.evidence_exact, Hydra.Evaluator.Remote.Poll.verified_page, Hydra.Evaluator.Remote.Poll.verified_rejection, Hydra.Evaluator.Remote.Poll.verified_status, Hydra.Evaluator.Remote.Poll.verified_failure, Hydra.Evaluator.Remote.Poll.verified")
A caller with independent evidence for one page can apply `verifyPage` to a qualified reader before polling. Compare the complete assembled source, ordered reports and optional outcome separately. Keep the attempt, starting ordinal, every report ordinal, presence of the seal and its exclusive count. The caller must choose the expected page boundaries, even when a provider could return a shorter prefix.

An active successful poll appends exactly the checked report bytes and advances from the original reader’s page. Checking raw bytes with `id` establishes equality to the expected page. For component fingerprints require the expected values to describe the trusted page and the fingerprint to distinguish its payloads from different received payloads. Equal lengths alone fail this test. Provider snapshot labels keep their original interpretation.

A mismatch raises an IO error after the read and before the cursor can merge an earlier marker. Other statuses and reader errors pass through unchanged. A completed cursor can answer locally without another check. The caller still needs evidence for the earlier prefix, any retained marker and the origin of the expected page.
:::

:::proof "qualified-page-evidence"
In `EvaluatorReportChunks.lean` the same five terminal ranges carry the same label and split, with the final byte changed. The independently expected outcome stops the poll. In a separate resumed read the cursor already has a marker. A writable copy returns an open page with a different report. Change just the expected report or just the expected seal and both polls fail. Matching open evidence permits the usual marker reuse. Retrying against the original journal with its own expected page recovers the original report and outcome.
:::

:::theorem "native-record-byte-coverage" (parent := "journal-evaluator-implementation") (uses := "native-record-range-calls, native-record-origin") (lean := "Hydra.Evaluator.ReportRanges.BlobRange.covering, Hydra.Evaluator.ReportRanges.BlobRange.RangeSequence, Hydra.Evaluator.ReportRanges.BlobRange.RangeSequence.byte, Hydra.Evaluator.Grpc.RecordRange.Assembled, Hydra.Evaluator.Grpc.RecordRange.Assembled.byte, Hydra.Evaluator.Grpc.RecordRange.Calls.assembled, Hydra.Evaluator.Grpc.RecordRange.Pull.byte_coverage")
A successful native pull assembles each record field from its accepted replies in call order. Each byte in the result belongs to exactly one accepted occurrence at that field’s offset, even when several replies carry equal bytes. With the matched callback premise, that occurrence also identifies the supplied component slice.
:::

:::proof "native-record-byte-coverage"
Filter the original call trace by field. Each accepted transition starts at the length accumulated so far. Induction gives both ordered assembly and the unique covering occurrence. `EvaluatorRecordCoverage.lean` checks repeated chunks, a late seal, and a sealed empty outcome.
:::

:::theorem "grpc-evaluation-large-record-transport" (parent := "journal-evaluator-implementation") (uses := "postgres-open-source-delivery, postgres-terminal-delivery, native-record-byte-coverage, postgres-journal-range-progress, qualified-page-evidence, qualified-report-byte-coverage, qualified-record-retry, native-record-origin, native-record-range-calls, grpc-evaluation-record-admission, unbound-start-page-budget, sqlite-journal-range-reads, protected-range-poll, native-evaluation-range-fallback, qualified-terminal-route, qualified-record-serving, qualified-open-source-page, sqlite-open-source-slices, sqlite-record-component-slices, qualified-range-serving, managed-restart-producer") (tags := "open-obligation")
*Open obligation.* The {bpref "qualified-page-evidence"}[optional reader check] requires independent evidence that ordinary evaluator routes do not supply automatically. Establish the deployment premises of {bpref "grpc-evaluation-record-admission"}[bounded reconstruction]. Verify compatible reader routes and range methods or an alternative covering every admitted record. Connect physical calls and codec behavior to {bpref "qualified-range-serving"}[report delivery] and {bpref "qualified-open-source-page"}[open pages]. Justify the {bpref "native-record-origin"}[slice and identity assumptions]. Establish raw row, snapshot and history correspondence for {bpref "sqlite-open-source-slices"}[open SQLite reads], {bpref "sqlite-record-component-slices"}[component query fields], {bpref "postgres-open-source-delivery"}[open PostgreSQL reads] and {bpref "postgres-terminal-delivery"}[PostgreSQL terminal rows] on the {bpref "qualified-terminal-route"}[terminal route]. Connect {bpref "native-record-range-calls"}[successful record reads] to physical delivery, including legacy methods, and show that each observed seal describes that journal’s retained terminal. The source and report digest alone cannot bind a terminal. Connect {bpref "qualified-terminal-refusal"}[interruption], malformed replies and recovery on fresh calls to physical delivery.
:::

:::definition "remote-evaluation-cursor" (parent := "journal-evaluator-implementation") (uses := "durable-evaluation-journal, remote-evaluation-page-cursor") (lean := "Hydra.Evaluator.Remote.Cursor.acceptPage, Hydra.Evaluator.Remote.Progress, Hydra.Evaluator.Remote.Progress.delivery, Hydra.Evaluator.Remote.poll, Hydra.Evaluator.Remote.backend")
Poll validates attempt and source. One advance exposes cursor and fresh rows together, retaining terminal count during drain. Convenience replay starts at zero with idle and cancellation stops. One-step recovery must restore both position and recorded observations or obligations.
:::

:::theorem "replacement-report-prefix-comparison" (parent := "journal-evaluator-implementation") (uses := "remote-evaluation-cursor, evaluation-replacement-reports") (lean := "Hydra.Evaluator.Remote.RecoveryPrefix.compare, Hydra.Evaluator.Remote.RecoveryPrefix.Confirmed, Hydra.Evaluator.Remote.RecoveryPrefix.Confirmed.report, Hydra.Evaluator.Remote.RecoveryPrefix.Confirmed.terminalCount")
Compare a retained nonempty prefix with a replacement attempt from ordinal zero. Short pages advance by their actual count. An empty open page defers comparison, and a seal shorter than the required prefix refuses it. Keep the first observed seal across later replies.

A confirmed comparison carries the replacement attempt, source and observed rows. At each index the ordinal and supplied encoding agree with the retained prefix. Use a faithful encoding for byte equality. A retained seal covers at least that prefix and may describe a failed attempt or additional reports. Current dispatch, protected journal identity and authorization for further work require their own observations.

In `EvaluatorReportChunks.lean`, remove the original SQLite journal after reading the prefix. Compare it with a separately protected successor over h2c using one-row replies. The fixture defers on an empty page, preserves the seal when later replies omit it and rejects changed bytes, crossed ordinals or source, a missing row after a visible seal and a premature seal.
:::

:::theorem "runtime-page-delivery" (parent := "journal-evaluator-implementation") (uses := "bounded-page-delivery-refinement, remote-evaluation-cursor") (lean := "Hydra.Evaluator.Remote.Poll.fresh, Hydra.Evaluator.Remote.Poll.observed, Hydra.Evaluator.Remote.Poll.response, Hydra.Evaluator.Remote.Poll.retained, Hydra.Evaluator.Remote.Poll.afterPage, Hydra.Evaluator.Remote.Poll.projection, Hydra.Evaluator.Remote.Poll.terminal, Hydra.Evaluator.Remote.Poll.cached, Hydra.Evaluator.Remote.Poll.failed, Hydra.Evaluator.Remote.Poll.retry, Hydra.Evaluator.Remote.Poll.interrupted")
Successful open poll witnesses an actual session-valid page at the cursor. Typed reply preserves it. Progress carries exactly its ordered rows. The cursor keeps the first marker despite later omission. Bounded pull and page project to that delivery list, ending at terminal count with retained count and outcome but no coverage claim. Drained cursors can replay locally at positive limit.

Propagated I/O exceptions originate in reads, including decoding. Same-cursor retry success fits the session. A first-row job followed by failure at the next cursor implies no end delivery on that first poll. The model inbox preserves the job through all later deliveries.
:::

:::theorem "resumed-report-prefix" (parent := "journal-evaluator-implementation") (uses := "runtime-page-delivery") (lean := "Hydra.Evaluator.Remote.Poll.Calls, Hydra.Evaluator.Remote.Poll.Calls.positions, Hydra.Evaluator.Remote.Poll.Calls.prefix_iff, Hydra.Evaluator.Remote.Poll.Calls.complete_iff, Hydra.Evaluator.Remote.Poll.mixed_readers")
Across finitely many polls, the consumer appends exactly the fresh reports. Their ordinals run consecutively from the resumed cursor, which advances by the number of rows received. Readers and limits may change. Empty pages and I/O failures consume no positions. A retry starts at the retained cursor.

The resulting list is a prefix of a proposed journal exactly when the resumed prefix agrees and every fresh report matches its ordinal there.

At completion, equality with the full list additionally requires its length to match the retained count. Two readers can agree on attempt, source, count and outcome yet supply `[false, true]` from `[false, false]` and `[true, true]`.
:::

The caller must establish one history and the provenance and interpretation of its rows. Actual callback and dispatch effects remain open.

:::theorem "protected-range-poll" (parent := "journal-evaluator-implementation") (uses := "protected-journal-pull, runtime-page-delivery, resumed-report-prefix") (lean := "Hydra.Evaluator.ReportRanges.History.Compatible, Hydra.Evaluator.ReportRanges.History.protected_poll")
Assume a successful protected pull and a page reader returning that value. An open report cursor accepts exactly when the report limit is positive, attempt, source and ordinal agree, any two visible seals match and any retained or returned count permits the next row.

Success appends exactly the protected report and advances one ordinal, even for empty bytes. The updated rows form a prefix of the protected rows exactly when the prior rows did.
:::

In `EvaluatorReportChunks.lean` a conflicting seal at byte zero rejects the page. A seal seen only later stays hidden from the poller. The cursor can still expose the prior outcome when it reaches that count. Authenticate outcomes across reads.

:::theorem "native-evaluation-range-retry" (parent := "journal-evaluator-implementation") (uses := "retained-report-chunk-calls, protected-journal-pull") (lean := "Hydra.Evaluator.Grpc.retryRange, Hydra.Evaluator.Grpc.Fallback.retry_unavailable, Hydra.Evaluator.Grpc.Fallback.retry_other, Hydra.Evaluator.Grpc.Fallback.retry_success, Hydra.Evaluator.Grpc.Fallback.retry_delivered")
Within a qualified pull, an observed `UNAVAILABLE` status at a positive byte offset triggers one more read at that offset. It keeps the endpoint, request, reconstruction budget and absolute deadline. The second result stands. At byte zero, on legacy routes or after any other observation, the first result stands.

Every decoded success comes from the original read action, possibly after one unavailable observation. Delivery evidence for individual successes extends to the range session. Only accepted fragments advance its prefix. When a pull fails, a new pull starts at zero.
:::

Matching authority, binding, length and seal can still admit a hybrid report from divergent histories. The loopback fixture observes the splice with and without an interrupted suffix. Both cases require one immutable journal history.

:::theorem "native-evaluation-range-fallback" (parent := "journal-evaluator-implementation") (uses := "protected-range-poll, runtime-page-delivery, native-evaluation-range-retry") (lean := "Hydra.Evaluator.Grpc.Fallback.linked, Hydra.Evaluator.Grpc.Fallback.protected_fallback")
Start with a valid page limit. Suppose each ordinary call returns `RESOURCE_EXHAUSTED` as the client halves that limit down to one. When the subsequent range pull succeeds on the same endpoint, deadline, reader budget, authority mode, attempt and ordinal, the actual reader returns that reconstruction. This holds with or without a qualified authority.

For an active cursor, require the fragments to come from the handler and its applied snapshots and the protected prefix to contain the requested report. The poll accepts exactly the compatible page and appends one record at that ordinal.
:::

In `EvaluatorReportChunks.lean`, an attributed profile seals a single 16,777,267-byte diagnostic in SQLite. The default server refuses it even with a high reader budget. Once the server permits that size, the default reader and a reader one byte short still refuse. With both budgets high enough, the qualified reader recovers the original binding, bytes and seal in 17 ranges without another Start. A larger report can exceed either configured budget.

:::theorem "protected-journal-prefixes" (parent := "journal-evaluator-implementation") (uses := "protected-shard-page-history, resumed-report-prefix") (lean := "Hydra.Evaluator.Remote.PageHistory.Writes, Hydra.Evaluator.Remote.PageHistory.Writes.prefix, Hydra.Evaluator.Remote.PageHistory.Writes.origin, Hydra.Evaluator.Remote.PageHistory.CoveredPage, Hydra.Evaluator.Remote.PageHistory.CoveredMarker, Hydra.Evaluator.Remote.PageHistory.Reads, Hydra.Evaluator.Remote.PageHistory.Reads.replay, Hydra.Evaluator.Remote.PageHistory.Reads.positions, Hydra.Evaluator.Remote.PageHistory.prefixes, Hydra.Evaluator.Remote.PageHistory.consumer_ahead")
Compare a fresh writer and a reader starting at ordinal zero for the same attempt and source. Require one protected cut covering the binding, acknowledged appends and seals, and bytes and markers exposed by successful polls. At any later served snapshot, the acknowledged and received rows are both prefixes of that snapshot. When both sides observe completion, the ordered bytes and outcome agree.

The producer counts acknowledgements at the next ordinal. A lost append reply can leave the reader ahead. The reader counts physical rows, including repeated records. It can retain a marker from an earlier page and reach completion on a later one.
:::

`EvaluatorReportChunks.lean` serves `[x, x]` and `[y, y]` over qualified gRPC endpoints backed by writable copies of one SQLite journal. Both copies have the same authority, source, attempt, count and seal. Switching after one row completes `[x, y]`. The deployment must establish a single protected history. Capture and application callbacks need their own correspondence.

:::theorem "protected-report-inbox" (parent := "journal-evaluator-implementation") (uses := "protected-journal-prefixes, report-inbox-exact-retention") (lean := "Hydra.Evaluator.Remote.PageHistory.Receipt, Hydra.Evaluator.Remote.PageHistory.Receipt.observed, Hydra.Evaluator.Remote.PageHistory.Receipt.witnesses, Hydra.Evaluator.Remote.PageHistory.Receipt.accounted, Hydra.Evaluator.Remote.PageHistory.duplicate_gap")
Attribute each arrival at an empty inbox to the delivery list of a successful active poll for one attempt. Require a common protected cut for each resumed prefix, retained seal and exposed page. Readers and page sizes can change across calls, including retries after interruption. At any common later served snapshot, each report agrees with the interpretation of the bytes at its ordinal. A delivered marker agrees with the snapshot’s count and outcome and carries no name coverage.

Use one interpretation that assigns equal answers to equal names in that snapshot. The inbox retains exactly the delivered events, even with reordering, repetition or omissions. It becomes ready exactly when the seal and every position of that snapshot have arrived. This requires external attribution of the arrivals to the actual calls. It leaves registration and application checkpoint effects open.
:::

:::proof "protected-report-inbox"
Extend the protected read history by the poll supplying each event. The prefix law locates the fresh rows. Completion identifies the seal even when the final page omits it. Index the interpreted snapshot by ordinal to construct a compatible inbox, then apply {bpref "report-inbox-exact-retention"}[exact retention].

Two polls return identical report bytes at positions zero and one. The first page exposes a seal for two reports. The second poll completes with only position one and the retained seal in its delivery list. Give a fresh inbox the seal first. Positions one and zero make it ready in that order. Two deliveries of position one leave it waiting for zero.
:::

:::theorem "qualified-acknowledged-report" (parent := "journal-evaluator-implementation") (uses := "qualified-evaluation-first-page, protected-journal-prefixes") (lean := "Hydra.Evaluator.Grpc.Page.Selected, Hydra.Evaluator.Grpc.Page.acknowledged")
Ask the checked reader for one report at an acknowledged ordinal. Suppose it returns a page on the first unary response. Match that physical response to the installed callback and require both codec checks for this request. At the same protected cut as the writer, the callback must supply the selected serving snapshot’s source, payload at that position if present, and visible marker.

The returned page contains exactly the acknowledged bytes at the requested ordinal, with the original attempt and source. The callback validates the ordinal and response fitting cannot silently remove the only report. The snapshot can be open. This result excludes range reconstruction and gives no delivery guarantee.
:::

:::theorem "qualified-range-serving" (parent := "journal-evaluator-implementation") (uses := "qualified-read-envelope, native-evaluation-range-fallback, grpc-evaluation-report-chunks") (lean := "Hydra.Evaluator.Grpc.Chunk.Decoded, Hydra.Evaluator.Grpc.Chunk.Paired, Hydra.Evaluator.Grpc.Chunk.decoded_of_callBlob, Hydra.Evaluator.Grpc.Chunk.associated, Hydra.Evaluator.Grpc.Chunk.delivered, Hydra.Evaluator.Grpc.Chunk.ranged")
Fix a qualified listener, deadline, authority label, attempt and report ordinal. For every offset and successful unary response, including responses that later fail decoding, match the deframed bytes to a successful call of the registered chunk handler on the exact singleton request. Assume that this request decodes as submitted and that distinct chunks passing the respective validations cannot have the same qualified encoding in that reply.

A decoded fragment then came from the supplied reader at that attempt, ordinal and offset with the full chunk limit and the metadata bound. The full report length fits both reconstruction budgets, which can differ. This derives the delivery premise for the range session. After ordinary page exhaustion and a successful pull, the registered authority label and returned echo both match the requested label. If every successful reader call serves a snapshot above the common protected cut, the pull meets the restart law’s range premise.

The deployment must establish physical routing, delivery and storage continuity. In `EvaluatorReportChunks.lean`, two requests for the last byte with limits one and one MiB produce identical qualified replies. The reader observes different limits. Response bytes alone cannot identify the request.
:::

:::theorem "qualified-report-byte-coverage" (parent := "journal-evaluator-implementation") (uses := "qualified-range-serving") (lean := "Hydra.Evaluator.ReportRanges.Trace.byte_coverage, Hydra.Evaluator.Grpc.Chunk.covering, Hydra.Evaluator.Grpc.Chunk.byte_coverage")
Suppose the qualified page requests exhaust their limits down to one row and the report pull succeeds. Under the pairing and codec premises of {bpref "qualified-range-serving"}[range serving], the installed reader returns one row. For each byte position in that row, exactly one accepted reply covers the position. The handler returned that reply’s chunk at its reported offset and the byte at the corresponding local index equals the reader’s byte.

Count accepted replies, including occurrences with equal payloads. A retry can invoke the handler twice at one offset. An empty report has no byte positions to check. These witnesses establish neither physical delivery nor a common storage history.
:::

:::proof "qualified-report-byte-coverage"
Induct over the calls in the successful pull. Before each step, positions past the accumulated bytes have no covering reply. The next range starts at the accumulated length. Appending its bytes preserves earlier positions and fills exactly the new interval.
:::

In `EvaluatorReportChunks.lean`, the callback reports absence at eight MiB in the 17-range diagnostic. The installed reader stops at that ninth request with a not-found error. Restoring the callback lets a fresh read start at zero and recover the complete row and seal.

:::theorem "qualified-acknowledged-range" (parent := "journal-evaluator-implementation") (uses := "qualified-range-serving, protected-journal-prefixes") (lean := "Hydra.Evaluator.Grpc.Fallback.Ranged, Hydra.Evaluator.Grpc.Fallback.acknowledged, Hydra.Evaluator.Grpc.Fallback.payload, Hydra.Evaluator.Grpc.Fallback.applied, Hydra.Evaluator.ReportRanges.History.OpenRelay, Hydra.Evaluator.Grpc.Fallback.acknowledged_relay")
A qualified read exhausts its ordinary page requests down to one row, then completes the range pull. For those coordinates require that every decoded success matches a return from the supplied chunk handler. Each successful handler read must supply the corresponding slice, source and marker from a serving snapshot above the writer’s protected cut. Different offsets may use different snapshots.

Protect the requested ordinal itself. Protecting only earlier reports allows two continuations. With the acknowledged row covered, the checked reader recovers exactly that row and its source. The marker comes from byte zero. An open observation stays open when a later fragment sees a seal. For an unmarked single-report request, the actual reader and range exchange supply the same page to the open relay. The payload projection retains the protected source and acknowledged bytes in order. Each typed serving snapshot extends that projection. Delivery to the actual handler and fidelity of its storage reads remain deployment obligations.
:::

:::theorem "managed-restart-producer" (parent := "journal-evaluator-implementation") (uses := "managed-start-lost-reply, detached-managed-replay, qualified-acknowledged-range") (lean := "Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Grpc.Owner, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Grpc.resumed_producer, Hydra.Evaluator.IetsJournal.poll_line")
Match the lost Start of a fresh attempt and the successful retry to their managed handlers. Require stable grant assignment, retention of the winner, and the owner’s journal begin rule. Attribute acknowledged writes to the first callback at the specified journal and begin point. The caller must establish physical order and delivery. Both calls used the same charged dispatch. The first admitted the attempt and the retry reported existing.

For a successful ranged read on the retry route under {bpref "qualified-acknowledged-range"}[the protected read conditions], suppose the acknowledged bytes are the UTF-8 encoding of a line that parses to a report. With no prior seal, if the byte-zero marker is absent or decodes for the attempt and source with a valid count, `pollFresh` on the Iets reader accepts exactly that ordinal, report and original line. The read uses its own reconstruction budget. This proves neither that the producer reported truthfully nor that every admitted record can be transported.

`EvaluatorGrpcDeadline.lean` uses a managed callback and real SQLite journals. The server refuses page limits 5, 2 and 1 to exercise fallback. The checked reader retries one interrupted suffix at the same offset. The first pull returns the original open row even though the journal sealed after byte zero. A second pull switches to a divergent copy after the first chunk. Both copies now have the same seal and length. The resulting line parses but matches neither stored line.
:::

:::theorem "managed-restart-report" (parent := "journal-evaluator-implementation") (uses := "managed-restart-producer, qualified-acknowledged-report") (lean := "Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Grpc.resumed_report")
Match a lost protected Start reply to a successful managed handler on a fresh attempt. Reopen the worker and retry the same named grant. Require stable assignment lookup, a retained winner and the managed begin rule for both calls. Attribute the protected writes to the first callback’s journal and begin point. The deployment must establish physical order, delivery pairing and the shared protected history.

Both submissions followed dispatch checks for the same assignment. The first handler admitted the attempt and the successful retry reports existing. A one-row read on the retry route under {bpref "qualified-acknowledged-report"}[the serving assumptions] recovers the acknowledged report at that ordinal. This does not establish that an evaluator process ran or that its report was true.

`EvaluatorGrpcDeadline.lean` withholds the Start response, reopens the journal and reservation ledger, reads ordinal zero and continues at ordinal one. A split copy with the same label, operation, first row and replay response can return different bytes at ordinal one. A separate callback returning the correct bytes at the wrong ordinal is rejected.
:::

# Durable shard discovery

:::group "shard-discovery-implementation"
Durable shard discovery
:::

:::definition "iets-shard-placement" (parent := "shard-discovery-implementation") (uses := "snapshot-placement-validation") (lean := "Hydra.Evaluator.ShardPlanner.Geometry, Hydra.Evaluator.ShardPlanner.Geometry.owner_append, Hydra.Evaluator.ShardPlanner.Inventory.plan_valid, Hydra.Evaluator.ShardPlanner.Inventory.validate_offer")
Bounded hash buckets retain exact geometry. Paths keep their owner once the prefix reaches partition depth. The common finite planner selects compatible offers. Validation checks original offers and charge vectors. Advice alone establishes neither grants nor coverage.
:::

:::definition "remote-evaluation-chunks" (parent := "shard-discovery-implementation") (uses := "iets-shard-placement, evaluation-shard-session") (lean := "Hydra.Controller.ParallelEvaluation.Calls.grpc, Hydra.Controller.ParallelEvaluation.Calls.attributed, Hydra.Controller.ParallelEvaluation.profileFor, Hydra.Controller.ParallelEvaluation.attributionFor, Hydra.Controller.ParallelEvaluation.run, Hydra.Controller.ParallelEvaluation.runAssigned, Hydra.Controller.ParallelEvaluation.Result.allSuccessfulSeals")
Authorized chunks share input and context. Profiles bind snapshot, context, geometry, authority and origin store. Legacy profiles add invocation. Attributed Start reuses static profiles with distinct durable journal tokens. Independent polls permit per-worker callbacks. A drained seal closes a successful read. Coverage and effective context require external evidence.
:::

:::definition "iets-controlled-v2-launch" (parent := "shard-discovery-implementation") (uses := "iets-journal-route-binding, iets-evaluation-backend") (lean := "Hydra.Evaluator.IetsContext.Contract.context, Hydra.Evaluator.IetsContext.fromDescriptor, Hydra.Evaluator.IetsContext.Launch.matches_exact, Hydra.Evaluator.IetsContext.Launch.prepare")
* Controller — v2 binds source and evaluator NAR hashes and pinned `nix-store`. Configure `Contract.snapshot`, `Contract.context` and `rawArgs`.
* `hydra-evaluator-worker` — matching profile and existing absolute `controlledScratch` directory. Reject malformed reserved contexts. Start requires retained operation and exact profile bytes.
* Fresh launch — verify both NARs via local daemon. Require reference-free regular UTF-8 source ≤64 KiB without NUL and pass verified text as expression.

Iets evaluates self-contained expressions in a fixed directory and clean environment. Evaluation is pure, restricted and offline with IFD disabled. Relative imports, external fetches, flakes, arbitrary arguments and aggregates need another contract. Trust pinned Nix and Iets, stable contents and authorized journal and origin access. Unreported names remain unknown.
:::

:::theorem "iets-controlled-inventory-launch" (parent := "shard-discovery-implementation") (uses := "iets-controlled-v2-launch, iets-mixed-profile-admission") (lean := "Hydra.Evaluator.Iets.spawnArgs, Hydra.Evaluator.Iets.controlled_spawn, Hydra.Evaluator.IetsContext.Launch.environment, Hydra.Evaluator.IetsInventoryLive.prepareCommand, Hydra.Evaluator.IetsInventoryLive.Command.capture")
Given a verified launch and prepared arguments, the Iets process request disables environment inheritance, sets the working directory to `/` and passes exactly the bound environment, executable and prepared arguments after `eval-jobs`. Both ordinary reports and raw mixed rows use this process constructor.
:::

For direct attributed profiles, combine the {bpref "iets-controlled-v2-launch"}[verified raw context] with the versioned inventory descriptor. The worker checks the collector flag and one copy of the descriptor’s partition before the fixed evaluation options. After verifying the source and tool, it substitutes the expression for the source path. The environment sets `IETS_OFFLINE=1`, disables evaluator caching and fallback, and restricts Nix evaluation. The row limit remains part of the profile binding. Ordinary unqualified profiles retain their existing environment behavior. Managed execution still refuses mixed capture.

With the pinned Lean environment, a local Nix daemon and writable scratch, run `lake env python3 lean-tests/control/IetsControlledInventory.py IETS SQLITE NIX_STORE` with absolute executable paths. A loopback server supplies a fresh fixed-hash input. Both unqualified pure collector calls exit successfully. Setting only `IETS_OFFLINE` changes the job into a diagnostic. Under either inherited setting the qualified worker reports the nested job and rejects the fetch without contacting the server. Removing forced recursion prevents profile installation. A wrong evaluator NAR produces a zero-row preparation refusal. The test covers these client settings on one host. Authenticating the store and the common input across hosts remains a deployment obligation.

:::theorem "iets-controlled-prelaunch-observation" (parent := "shard-discovery-implementation") (uses := "iets-controlled-v2-launch, absence-requires-coverage") (lean := "Hydra.Evaluator.IetsJournal.observeTerminal_process_error, Hydra.Evaluator.IetsJournal.TerminalOutcome.validReportCount, Hydra.Evaluator.IetsJournal.prelaunch_lookup_unknown")
Preparation failure before spawn records terminal refusal with zero reports and all names unknown. Spawn or process I/O failure leaves the journal open. Direct-pool settlement and release require the original exact grant and release policy.
:::

:::theorem "iets-journal-route-binding" (parent := "shard-discovery-implementation") (uses := "remote-evaluation-chunks, durable-evaluation-operation-attribution") (lean := "Hydra.Controller.ParallelEvaluation.Input.profileBindingFrom_sound")
Attributing a recovered worker profile to the configured operation reproduces the retained journal binding.
:::

:::theorem "attributed-shard-first-page" (parent := "shard-discovery-implementation") (uses := "iets-journal-route-binding, legacy-start-trace, runtime-page-delivery") (lean := "Hydra.Controller.ParallelEvaluation.Calls.attributed_first_page")
On the ordinary route, pair an attributed Start with its handler and assume a faithful begin. The accepted Start projects to an exchange. For the same operation token, attempt and recovered profile, a successful first poll returns the same bound source. The typed reply carries exactly the decoded rows available for scope checking, even on an open page.
:::

:::theorem "protected-shard-first-page" (parent := "shard-discovery-implementation") (uses := "iets-journal-route-binding, protected-evaluator-rpcs, runtime-page-delivery") (lean := "Hydra.Controller.ParallelEvaluation.Calls.protected_admission, Hydra.Controller.ParallelEvaluation.ProtectedAdmission.classify, Hydra.Controller.ParallelEvaluation.ProtectedAdmission.replay, Hydra.Controller.ParallelEvaluation.Calls.protected_first_page")
Assume paired delivery and faithful begin decisions. A received fresh admission and a subsequent successful Start at the same attempt recover the full request if the second invocation sees the first winner. An existing reply in isolation can also observe a prelaunch seal. With matching authority, operation, attempt and profile binding, a successful first poll on the direct protected route supplies the bound source and decoded rows for scope checking.
:::

History continuity, callback effects and dispatch timing need separate evidence. A moved listener uses the {bpref "web-shard-page-opening"}[journal read exchange].

## Which child reports can the parent accept?

:::definition "sqlite-shard-frontier" (parent := "shard-discovery-implementation") (uses := "scoped-shard-frontier, shard-settlement-receipt") (lean := "Hydra.Controller.ShardAuthority.SQLite.openRegistry, Hydra.Controller.ShardAuthority.Ledger.Registry.ensurePartition, Hydra.Controller.ShardAuthority.Ledger.initialPartition_exact, Hydra.Controller.ShardAuthority.Ledger.initialPartition_perm, Hydra.Controller.ShardAuthority.Ledger.Snapshot.matchesInitial_iff, Hydra.Controller.ShardAuthority.SQLite.static_registration, Hydra.Controller.ShardAuthority.Ledger.Registry.submit, Hydra.Controller.ShardAuthority.Ledger.Registry.snapshot")
For an immutable parent, check scope and settlement before comparing operation and current child epoch at write time. One transaction can retire the predecessor, install all declared successors and retain the receipt.

Dynamic initialization installs the root obligation. Static initialization commits parent, partition descriptor and peers atomically. Normalization preserves distinct-key nonempty inventories independent of order. The transaction compares the encoded peer keys and scopes with the submitted inventory. After registration or retry, SQLite reads a separate snapshot. Success requires the same parent and exactly the original peers in any order, including retired peers. A successor has a predecessor and contributes no initial peer. The check establishes neither the order of later publications nor coverage of the requested jobs.

In `ShardAuthority.lean`, an unchanged descriptor fails to reopen after losing a peer, gaining an extra peer, changing a scope or assigning a false predecessor. Adding whitespace to a stored key or scope also fails even when the decoded JSON is unchanged. Reordering the initial peers after retirement or delegation preserves the binding and the successor.

SQLite batches ≥64 KiB use stdin with unchanged connection and exit checks. Linux tests accept and replay positive and partial-failure seal bindings exceeding the argument limit.
:::

:::definition "sqlite-shard-positive-receipts" (parent := "shard-discovery-implementation") (uses := "sqlite-shard-frontier, canonical-shard-report-citation") (lean := "Hydra.Controller.ShardAuthority.Ledger.Report, Hydra.Controller.ShardAuthority.Ledger.Registry.acceptReport, Hydra.Controller.ShardAuthority.Ledger.Registry.reports")
Fresh positives require current scope, assignment and validated ordinal. Store the physical receipt and first citation per segmented name. Historical replay recovers that citation across reassignment. Compatible replacements preserve it. Conflicting facts are refused.
:::

:::theorem "sqlite-static-shard-order" (parent := "shard-discovery-implementation") (uses := "sqlite-shard-frontier, sqlite-shard-positive-receipts") (lean := "Hydra.Controller.ShardAuthority.SQLite.readStaticCheckpoint, Hydra.Controller.ShardAuthority.SQLite.assignedAt, Hydra.Controller.ShardAuthority.SQLite.static_history")
A successful static checkpoint read returns the requested parent and original peers, independent of peer order. Each first command consumes a fresh operation ID. Each physical publication has a fresh address and uses the assignment left by the preceding command receipts. A replacement may return its predecessor’s first citation.
:::

The SQLite gateway marks a new static partition for ordered capture in its creation transaction. Each subsequent writer checks that marker in the transaction recording a command or publication. A verifier returning false can produce a recorded refusal with one entry. A verifier exception, conflicting report or retry adds none. Follow the {ref "upgrade-shard-registry"}[registry upgrade procedure] to exclude older writers. Existing unmarked partitions retain ordinary reads, writes and replay. Even an empty legacy partition cannot supply order evidence.

In `ShardRestart.lean`, interrupted marker, history and physical receipt inserts roll back. In `ShardOpening.lean`, the gateway registers a positive before interruption. The conflicting replacement keeps its claim, the old worker’s attempted abandonment records one refusal, and the compatible replacement publishes at epoch three with the first citation before settlement. The history excludes seal decisions. Deployment still needs protected storage order, command policy, worker authentication and evidence of selection coverage.

:::theorem "sqlite-static-shard-recovery" (parent := "shard-discovery-implementation") (uses := "sqlite-static-shard-order, shard-joint-recovery") (lean := "Hydra.Controller.ShardAuthority.Delegation.Joint.peerFrontier, Hydra.Controller.ShardAuthority.Delegation.Joint.peer_permutation, Hydra.Controller.ShardAuthority.Delegation.Joint.peer_valid, Hydra.Controller.ShardAuthority.Delegation.Joint.peer_accounted, Hydra.Controller.ShardAuthority.SQLite.static_frontier, Hydra.Controller.ShardAuthority.SQLite.static_checked, Hydra.Controller.ShardAuthority.SQLite.static_recovery, Hydra.Controller.ShardAuthority.Delegation.Joint.restoreFrom, Hydra.Controller.ShardAuthority.Delegation.Joint.CheckedFrom.recovery, Hydra.Controller.ShardAuthority.Delegation.Joint.CheckedFrom.command, Hydra.Controller.ShardAuthority.Delegation.Joint.CheckedFrom.report")
Start replay with each original peer waiting at epoch zero. A successful static read gives the same starting frontier in either the submitted or retained peer order. Assume each peer’s names route to its own identifier. Check every successful command against the preceding state, including worker eligibility and settlement partition policy. For each physical publication, authenticate the submitted input and row, check scope membership and compare with the first citation at that cut.

Then each prefix preserves the earlier receipts and accounts for the union of peer domains. Even a refused claim naming an ineligible worker consumes its command ID. Each accepted submission was authorized at its position. Retrying either the submission or its first citation in the restored state returns that citation without changing the state.
:::

For peers `0` and `1`, starting with the manifest root `required-jobs` alone would refuse both first claims. If both peers denote the same name, no single owner routes it to both. Even disjoint peers can omit a required name or report jobs outside the selection. Establish selected-job coverage separately through the manifest and settled journal checks. Across promotion, an earlier read covered by the protected log remains a prefix of an order the new epoch can serve. Deployment must preserve that log and establish the serving condition. Retrieving the original evidence still requires the retained journal or an authenticated copy.

:::theorem "sqlite-recorded-shard-check" (parent := "shard-discovery-implementation") (uses := "checked-shard-citation, sqlite-shard-positive-receipts") (lean := "Hydra.Controller.ShardAuthority.Refinement.ReportCall.installed, Hydra.Controller.ShardAuthority.Refinement.ReportCall.recorded, Hydra.Controller.ShardAuthority.Refinement.ReportCall.replay")
Opening the Iets controller installs the SQLite report port. Assume that receipt lookup cannot return a fresh recording and that the write cannot return one without a checked scope. A fresh recording then requires a lookup miss, a successful journal check on the submitted report and a write call with that scope. The check concerns the submitted report. The returned first citation may come from another producer. Durable commit and the live assignment comparison still need storage evidence.

A prior receipt bypasses verification. In the replacement test a wrong-source check yields an unauthorized reply in isolation. The same check yields a replay if another controller records the exact receipt during the read.
:::

:::definition "shard-report-realization-materialization" (parent := "shard-discovery-implementation") (uses := "sqlite-shard-positive-receipts, remote-evaluation-chunks, realization-registration-replay") (lean := "Hydra.Controller.ShardAuthority.Materialize.workerIdentity, Hydra.Controller.ShardAuthority.Materialize.checkReport, Hydra.Controller.ShardAuthority.Materialize.accept, Hydra.Controller.ShardAuthority.Materialize.intentFor, Hydra.Controller.ShardAuthority.Materialize.reconcile")
The registry provider must check parent input, assigned journal row and normalized positive fact. Materialization trusts the canonical citation it returns. Return diagnostics separately. Agreement after replacement preserves the first journal, ordinal and origin store.

After positive commit, register by parent attempt, segmented name and entire selection using the first citation. Sweeps reuse citation and selection policy after interruption or reply loss. Provisioning supplies scope, epoch and durable producer binding.
:::

:::theorem "protected-shard-reconciliation" (parent := "shard-discovery-implementation") (uses := "sqlite-static-shard-recovery, shard-report-realization-materialization") (lean := "Hydra.Controller.ShardAuthority.Materialize.citation, Hydra.Controller.ShardAuthority.Materialize.Attempted, Hydra.Controller.ShardAuthority.Materialize.reconcile_selected, Hydra.Controller.ShardAuthority.Materialize.protected_reconcile")
Suppose a protected static checkpoint includes a first publication that cites itself. Serve a checked extension under the same parent, peer scopes and policy. The publishing worker was authorized at that publication’s position, even if another worker now owns the shard.

Require the later checkpoint’s inventory to include every restored canonical citation. The reconciliation query must return that same array. These are separate observations even on one database. For the matching parent attempt, require the original fact to decode and the selector to retain the requested selection. A completed reconciliation then includes a registration attempt with the original ordinal and encoded first citation. It retains the individual reply, including a conflict or IO error.

Recovering the original generation also needs an intact realization registry. This result neither excludes extra rows nor establishes producer coverage or subsequent dispatch.
:::

In `ShardReplacement.lean` the static checkpoint contains three publications of the same fact. Each cites the first producer. One successor used the original ordinal and the next used a different one. SQLite rejects both successor citations for the existing selection. With the evaluators offline, reconciliation returns the original evidence and generation.

:::theorem "shard-report-receipt-session" (parent := "shard-discovery-implementation") (uses := "shard-settlement-receipt, canonical-shard-report-citation") (lean := "Hydra.Controller.ShardAuthority.ReportRefinement.cite, Hydra.Controller.ShardAuthority.ReportRefinement.observe, Hydra.Controller.ShardAuthority.ReportRefinement.exchange_trace, Hydra.Controller.ShardAuthority.ReportRefinement.project_trace")
Map the controller’s `Ledger.Report` to a citation by parent, shard, assignment, ordinal, segmented name and fact. New and replayed receipts supply the canonical registration citation. Hiding authority effects and replacements yields a finite caller trace of the two-role choreography.
:::

:::theorem "shard-report-replacement-cut" (parent := "shard-discovery-implementation") (uses := "shard-report-receipt-session") (lean := "Hydra.Controller.ShardAuthority.ReportRefinement.replacement_across_cut")
A cut can hide either side of first positive commit. After replacement, retry refuses an uncommitted predecessor report or recovers the committed citation, leaving authority state unchanged. Guard on assignment at effect. An earlier journal check alone admits the stale write. {bpref "durable-shard-runtime-refinement"}[Runtime correspondence] remains open.
:::

:::definition "sqlite-shard-parent-seal" (parent := "shard-discovery-implementation") (uses := "sqlite-shard-positive-receipts, remote-evaluation-chunks, absence-requires-coverage") (lean := "Hydra.Controller.ShardAuthority.JournalBinding.Identity, Hydra.Controller.ShardAuthority.Sealing.replay, Hydra.Controller.ShardAuthority.Sealing.Observation.certify, Hydra.Controller.ShardAuthority.Sealing.openDecisionStore")
* Success — settle every obligation, replay each assignment and supply root coverage including superseded first citations. Deployment resolves retained identity to journal authority. Check exact attempt and source on every page, including empty terminal pages. Policy interprets outcomes and diagnostics. SQLite compares physical positives and preserves the first terminal receipt.
* Unresolved frontier — defer. Abandonment permits partial failure without absence claims.

Definite unmet eligibility retains reason and exact coverage replay citations. Missing routes, incomplete journals and over-budget replay cannot establish it.
:::

:::theorem "shard-parent-seal-observations" (parent := "shard-discovery-implementation") (uses := "sqlite-shard-parent-seal, scoped-discovery-coverage") (lean := "Hydra.Controller.ShardAuthority.Sealing.Observation.certify_requires_settlement, Hydra.Controller.ShardAuthority.Sealing.Observation.certify_reconciles_positives, Hydra.Controller.ShardAuthority.Sealing.Observation.lookup_denotes, Hydra.Controller.ShardAuthority.Sealing.Observation.lookup_absent_iff, Hydra.Controller.ShardAuthority.Sealing.Observation.lookup_unsatisfied_unknown")
Every checked candidate obligation has an exact settled assignment and replay agreeing with physical positives. Executable lookup denotes partial discovery. A name is absent exactly when it lacks a retained positive and a successful certificate covers it. Unmet eligibility leaves unreported names unknown.
:::

## Restarting discovery within a replay budget

:::definition "iets-shard-headless-run" (parent := "shard-discovery-implementation") (uses := "iets-journal-route-binding, shard-report-realization-materialization, shard-parent-seal-observations") (lean := "Hydra.Controller.ShardAuthority.IetsRun.openSQLite, Hydra.Controller.ShardAuthority.IetsRun.Service.claim, Hydra.Controller.ShardAuthority.IetsRun.Service.stream, Hydra.Controller.ShardAuthority.IetsRun.Service.reconcile, Hydra.Controller.ShardAuthority.IetsRun.Config.replayChildren, Hydra.Controller.ShardAuthority.IetsRun.Service.close")
On the immutable parent’s guarded frontier, install static peers and claim chunks by compiled producer identity. Reopen from retained profile, operation, attempt and artifact origin through the journal connector. Resumed streaming can register each ordinal-checked positive before child or parent closure.

Replay settled journals under the same bindings and positive projection. Root policy can certify coverage or record unmet finite selection with checked citations and no absence. Streams retain materialized prefixes and bound readers, pages and idle polls. Deployment supplies endpoint deadlines, effective context and durable selection and coverage policies.
:::

:::definition "iets-shard-replay-budget" (parent := "shard-discovery-implementation") (uses := "iets-shard-headless-run, sqlite-shard-parent-seal") (lean := "Hydra.Controller.ShardAuthority.Sealing.ReplayBudgetExceeded, Hydra.Controller.ShardAuthority.Sealing.replayWithin, Hydra.Controller.ShardAuthority.IetsRun.Service.close")
Sequential whole replay allows one extra row per child beyond remaining budget to detect overflow without a terminal marker. On overflow the driver reports shard, limit and observed lower bound. Parent stays open with original attempt and ledger assigned.

Gateway allowance is independent of trigger and profile. Positive allowances enable ordinary finite checkpoints. Mixed replay bounds whole journals and retains checked inventory frames until closure.
:::

:::definition "iets-durable-replay-checkpoint" (parent := "shard-discovery-implementation") (uses := "iets-shard-replay-budget, sqlite-shard-positive-receipts") (lean := "Hydra.Controller.ShardAuthority.ReplayCheckpoint.openSQLite, Hydra.Controller.ShardAuthority.ReplayCheckpoint.Store.verify, Hydra.Controller.ShardAuthority.Sealing.Observation.checkpointReplay, Hydra.Controller.ShardAuthority.IetsCoverage.Manifest.complete_append")
Ordinary replay combines terminal success with per-report checks composable over consecutive ranges. Match parent, retired assignment, settlement, policy version, journal and terminal count. SQLite compares normalized positives with immutable receipts and canonical facts atomically with ordinal advance. Decision awaits every terminal count and parent policy.

Each verification probes ordinal zero for expiry, marker and source. When a row is present, verification checks it against the same policy and frozen physical receipts before loading progress, even for a completed checkpoint. In the three-process SQLite fixture, a changed fact, substituted positive, omitted positive or invalid first row blocks verification. Returning to the retained journal recovers the same citation.

The provider must retain one journal history across passes. The probe cannot distinguish admissible rows with the same projection or verify the rest of a previously checked prefix. A replacement journal with the same binding and terminal count could otherwise combine a previously checked prefix with a different suffix. Missing routes, binding changes and compaction block certification. Successive passes can exceed one allowance cumulatively while reading only the probe and each new page. Parent closure still reads positive ledger and frontier together. SQLite and journal correspondence remain open.
:::

:::definition "shard-checkpoint-suffix" (parent := "shard-discovery-implementation") (uses := "iets-durable-replay-checkpoint") (lean := "Hydra.Controller.ShardAuthority.Refinement.PageAdvance, Hydra.Controller.ShardAuthority.Refinement.ReplayPages, Hydra.Controller.ShardAuthority.Refinement.CursorLoaded, Hydra.Controller.ShardAuthority.Refinement.WitnessReturned, Hydra.Controller.ShardAuthority.Refinement.VerifiedSuffix")
A verified suffix starts with the cursor returned by the probe lookup. Each page read starts in the state returned by that lookup or the preceding advance. The reader must return consecutive ordinals from the requested offset and between one and the requested number of rows. The page must match the attempt, source, terminal count and projected outcome. Inspection supplies the positives for a successful compare-and-advance call. At the terminal count the final query returns a witness for the same request and count.
:::

:::theorem "shard-checkpoint-ordinal" (parent := "shard-discovery-implementation") (uses := "shard-checkpoint-suffix") (lean := "Hydra.Controller.ShardAuthority.Refinement.ReplayPages.reject_misnumbered")
At a pending cursor, a reply with a misplaced ordinal rules out a verified suffix from that read state and request limit. This applies even if the report bytes and terminal otherwise agree.
:::

:::theorem "shard-checkpoint-decoding" (parent := "shard-discovery-implementation") (uses := "iets-durable-replay-checkpoint") (lean := "Hydra.Controller.ShardAuthority.Refinement.DecodedRow, Hydra.Controller.ShardAuthority.Refinement.ordinary_page")
Each successful ordinary typed page with a terminal comes from a raw read with the same request, input and output states, page coordinates and terminal count. Each raw row decodes at its own ordinal into the corresponding report and original JSONL line. The terminal decoder uses the returned page’s attempt and source. The typed reader projects the logical outcome from that observation.
:::

:::theorem "shard-checkpoint-bytes" (parent := "shard-discovery-implementation") (uses := "shard-checkpoint-decoding, shard-checkpoint-suffix, protected-shard-page-history") (lean := "Hydra.Controller.ShardAuthority.Refinement.ServedPages, Hydra.Controller.ShardAuthority.Refinement.ByteSuffix, Hydra.Controller.ShardAuthority.Refinement.ReplayPages.protected_suffix")
Fix a protected sealed journal for the assigned attempt. Assume that for every offset, limit and input state, each successful raw page for that attempt comes from a snapshot served above that cut. Require the snapshot source and terminal, and allow any prefix of its rows from that offset. Each call may use a different snapshot.

Then the ordinary verified pages from the loaded cursor read exactly the remaining protected bytes in order, with the same raw terminal on each page. The decoded pages feed the acknowledged checkpoint advances. This establishes the suffix read in this pass. A completed cursor has an empty suffix. The provider premise permits short or empty prefixes, so the separate opening probe premise still requires the exact first row when one exists.

In a two-journal SQLite check, the ordinary reader took the probe from the original journal and rows one and two from a replacement. The replacement reordered keys in the final job’s JSON and added managed execution evidence to the terminal. The attempt, source, count, projected job fact and completed outcome agreed. Verification with a positive projection and completion check returned the original receipt. This tests the verifier with those callbacks. The deployment must establish the common protected history.
:::

:::theorem "shard-checkpoint-probe" (parent := "shard-discovery-implementation") (uses := "shard-checkpoint-ordinal, protected-shard-page-history, shard-checkpoint-decoding") (lean := "Hydra.Controller.ShardAuthority.Refinement.CheckpointLoad, Hydra.Controller.ShardAuthority.Refinement.checkpoint_probe, Hydra.Controller.ShardAuthority.Refinement.checkpoint_report")
Before `Store.verify` returns paused or verified, the supplied settlement names the requested shard and assignment. The worker identity parses and resolves to a reader. Its read at ordinal zero with limit one returns the parsed producer attempt, exact source and a terminal whose outcome the marker function accepts. The report array is empty for count zero and otherwise contains exactly ordinal zero. Inspection must accept that row. For a positive, the lookup receives the parent, shard, assignment, ordinal, name and fact. For an advisory or empty page it receives no positive.

For the ordinary reader and resolver used by `Config.replayChecked`, assume a protected sealed history with at least one report. Require the raw probe at this call to serve a snapshot for that producer attempt above the protected cut. Then the raw page contains the exact first bytes at ordinal zero and the original marker. The reader decodes those bytes into the inspected report and original line. It decodes the marker at the assigned attempt and source. The resulting projection, accepted outcome and full protected row count feed the lookup at the state returned by the raw read. This result starts at the verifier call. It requires independent evidence for route selection and for the history served on later pages.

For a nonempty journal, a verified result entails a verified suffix. The remaining row count fits within the pass allowance. Every read requests the smaller of the page limit and the remaining count. A completed cursor needs no further page. With zero budget, only a completed cursor can verify.

The lookup returns a cursor within the count. It can default to zero when no checkpoint exists. In a separate SQLite check with a single advisory and no recorded parent or settlement, a zero row allowance returned paused at zero of one. Allowing one row required the guarded advance and returned unavailable.

In `ShardReplayCheckpoint.lean`, another journal has the same attempt, source and seal. Its first row has different bytes with the same positive projection and its last positive differs. At cursor two of three, the probe passes and checking ordinal two blocks verification. After the original journal completes, the same alternate reader supplies only the probe and verification returns the retained positives. The resolver must keep the same producer history across passes. Interpreting the lookup as a faithful ledger comparison still depends on SQLite.
:::

:::theorem "shard-checkpoint-frontier" (parent := "shard-discovery-implementation") (uses := "shard-checkpoint-probe, shard-checkpoint-bytes") (lean := "Hydra.Controller.ShardAuthority.Refinement.CoveredDecision, Hydra.Controller.ShardAuthority.Refinement.CheckpointCall, Hydra.Controller.ShardAuthority.Refinement.FrontierCalls, Hydra.Controller.ShardAuthority.Refinement.covered_frontier, Hydra.Controller.ShardAuthority.Refinement.FrontierCalls.length, Hydra.Controller.ShardAuthority.Refinement.FrontierCalls.listed, Hydra.Controller.ShardAuthority.Refinement.covered_requires_producer, Hydra.Controller.ShardAuthority.Refinement.CheckpointCall.observed")
A covered ordinary checkpoint decision verifies every occurrence in the supplied frontier, in order. Each occurrence needs a settlement for that obligation and a configured chunk. Recompiling the producer under that input and chunk with the retained attempt, authority, origin store and a profile must recover the settlement’s worker identity. The controller connects to the parsed identity and verifies that settlement. The next connection starts in the state returned by verification. The certificate call follows all entries. The returned children correspond one for one, even when a worker occurs twice.

For any such occurrence, assume a protected nonempty sealed history and the exact opening probe at the state returned by its connection. The verifier reads the protected first record and supplies the typed suffix from the loaded cursor. Recovering the remaining bytes additionally requires `ServedPages` at that same cut.

A SQLite control used two static peers with empty sealed journals and permissive settlement and certificate policies. Changing the traversal arguments blocked closure before connection. With either listed producer unavailable, closure remained uncertified, including on retry after the first checkpoint completed. Restoring both connections produced two children.

A separate control passed synthetic frontiers directly to the callback under the same permissive policy. Omitting one peer allowed one child. An entry with a changed epoch alone blocked coverage. Following it with the original entry allowed two children because the checkpoint witness checks for a matching entry anywhere in the list. The provider must establish a complete frontier with unique obligations and authoritative assignments. These checks alone establish neither valid delegation nor agreement of the evaluators.
:::

:::theorem "shard-checkpoint-citation" (parent := "shard-discovery-implementation") (uses := "shard-checkpoint-frontier, shard-checkpoint-probe") (lean := "Hydra.Controller.ShardAuthority.Refinement.EmptyPass, Hydra.Controller.ShardAuthority.Refinement.covered_citation")
For every listed settlement in a covered ordinary checkpoint decision, a child carries the configured parent, that obligation and the positives from the returned witness. Its citation names the settlement’s assignment and the parsed producer invocation and attempt. Its count equals the terminal count on the decoded probe at ordinal zero for that producer and source. The manifest accepts that outcome.

At count zero, verification loads cursor zero, receives a successful SQLite advance from zero to zero with no positives, then obtains the witness for the exact request. This holds even with a zero row budget. A lookup alone can return a default zero for a missing checkpoint. The result assumes the supplied frontier and does not authenticate the physical journal, establish uniqueness of entries or prove that the subsequent seal commits.
:::

In `ShardReplayCheckpoint.lean` an empty sealed journal cannot yield a witness before parent creation or before settlement. A different input under the same parent ID fails before and after the first successful pass. The exact request succeeds after restart and reads one fresh probe. Removing the journal route then blocks verification.

:::theorem "shard-checkpoint-decision" (parent := "shard-discovery-implementation") (uses := "shard-checkpoint-frontier") (lean := "Hydra.Controller.ShardAuthority.Refinement.covered_checkpoint")
Consider the ordinary checkpoint callback configured by `openSQLite` for a frontier with one settled entry. Assume the connection for its parsed worker serves the probe above a protected cut for that producer attempt with a sealed, nonempty journal. A covered decision requires the configured parent and chunk. The controller connects to the parsed identity and verifies the settlement under the version 2 policy using the assigned origin and the negotiated page limit.

The raw probe starts in the state returned by that connection. The decoded first report passes both chunk ownership and manifest checks. The terminal passes the manifest completion check. The lookup uses the resulting projection and protected count. The same typed reader and manifest inspector verify the suffix from the loaded cursor. The verified witness yields the sole returned child and the configured certificate call starts where verification finished.

The result starts at the callback. To recover the suffix bytes, additionally require `ServedPages` for the connected reader at the same cut as the probe. Authenticating the authority and its snapshots, opening the store, justifying earlier passes, SQLite persistence, certificate validity and committing the decision remain open.
:::

:::definition "iets-report-ownership" (parent := "shard-discovery-implementation") (uses := "iets-shard-headless-run, iets-durable-replay-checkpoint") (lean := "Hydra.Controller.ParallelEvaluation.reportInScope, Hydra.Controller.ParallelEvaluation.runAssigned, Hydra.Controller.ShardAuthority.IetsRun.Config.replayChildren, Hydra.Controller.ShardAuthority.IetsCoverage.Manifest.allowsReport")
Even permissible unrelated nonfatal diagnostics require path ownership above or below the split. Check whole pages before callbacks and recheck independently in full and incremental settlement replay. Only empty-path diagnostics cross shards freely. They block finite requests as prefixes of every required name.

Finish checkpointed runs before upgrade. Version 1 could skip diagnostic ownership. Version 2 cannot resume unsealed version 1 checkpoints. Existing receipts retain their meaning.
:::

## Which requests does the inventory cover?

:::definition "iets-finite-request-coverage" (parent := "shard-discovery-implementation") (uses := "iets-job-reports, shard-parent-seal-observations") (lean := "Hydra.Controller.ShardAuthority.IetsCoverage.Manifest.named, Hydra.Controller.ShardAuthority.IetsCoverage.Manifest.create, Hydra.Controller.ShardAuthority.IetsCoverage.Manifest.complete, Hydra.Controller.ShardAuthority.IetsCoverage.Manifest.certify")
Bind required names and optional normalized facts before launch. Each required name needs a first citation and a matching positive from exact replay of a settled assignment. Child failure, fatal diagnostics or errors on required prefixes block certification. Check prefixes globally because shallow errors can hide another shard’s job.
:::

:::definition "numbered-iets-replacement" (parent := "shard-discovery-implementation") (uses := "iets-shard-headless-run, canonical-shard-report-citation") (lean := "Hydra.Controller.ShardAuthority.Replacement.attempt, Hydra.Controller.ShardAuthority.Replacement.claim")
Headless replacement numbers attempts by chunk and compared epoch from initial claim through SQLite comparison and receipt. Revisiting a worker allocates a fresh key. All writers must agree on numbering and reserve the invocation for one parent across journals via shared allocation or disjoint ranges. First citations survive. Capacity and quiescence remain separate. Web placement stays configured.
:::

:::definition "iets-replacement-binding" (parent := "shard-discovery-implementation") (uses := "numbered-iets-replacement, iets-finite-request-coverage") (lean := "Hydra.Controller.ShardAuthority.SQLite.CheckClaim, Hydra.Controller.ShardAuthority.SQLite.openRegistry, Hydra.Controller.ShardAuthority.IetsRun.openSQLite, Hydra.Controller.ShardAuthority.IetsRun.Config.replayChildren")
The compact parent record fixes the request, source, snapshot, context and operation. The Iets adapter also checks the proposed producer and each assigned scope against the retained worker bindings. It reconstructs each profile with the common executable, arguments and partition. A replacement may use another profile key, journal authority and artifact store. No evaluator needs to answer this check.

Before a fresh assignment SQLite compares the ordered epochs of assigned scopes under its writer lock. Within one retained registry, the first assignment of a scope lengthens the list. Scopes keep their keys and every replacement advances an epoch. This assumes all writes use the registry and its history cannot be rolled back or replaced. A changed assignment or incompatible binding blocks a would-be grant without consuming its operation. Exact receipts still replay and stale epoch comparisons still record refusals.

Before either a new coverage certificate or a finite refusal, replay also checks the historic workers cited by the first positives and physical receipts. In `ShardReplacement.lean` a changed traversal option blocks replacement. A simulated older writer can still install the incompatible assignment. Even matching positive facts then leave certification pending under both bounded and whole replay. The first citation and realization key survive. A concurrent sibling claim invalidates the comparison and an exact retry can proceed.

The checks do not revalidate committed terminal receipts or establish journal continuity, effective inputs, execution quiescence or coverage outside the manifest.
:::

:::theorem "numbered-iets-attempt-injectivity" (parent := "shard-discovery-implementation") (uses := "numbered-iets-replacement") (lean := "Hydra.Controller.ShardAuthority.Replacement.attemptNumber_injective, Hydra.Controller.ShardAuthority.Replacement.attempt_injective, Hydra.Controller.ShardAuthority.Replacement.initial_attemptNumber, Hydra.Controller.ShardAuthority.Replacement.attempt_exists_iff, Hydra.Controller.ShardAuthority.Replacement.attempt_invocation")
Within a fixed partition, numbers determine chunk and compared epoch, preserving static initial numbering. Wire attempts retain parent invocation exactly when the number fits unsigned 64 bits.
:::

:::theorem "iets-finite-request-observations" (parent := "shard-discovery-implementation") (uses := "iets-finite-request-coverage") (lean := "Hydra.Controller.ShardAuthority.IetsCoverage.Manifest.certify_requires_positive, Hydra.Controller.ShardAuthority.IetsCoverage.Manifest.lookup_ne_absent, Hydra.Controller.ShardAuthority.IetsCoverage.Manifest.complete_refuses_requested_prefix")
Covered names have canonical positives matching any specified facts. Ignored named diagnostics lie outside every requested ancestry. The seal certifies no absence. Unlisted names remain unknown without an independent positive citation.
:::

:::theorem "iets-finite-selection-unsatisfied" (parent := "shard-discovery-implementation") (uses := "iets-finite-request-observations, shard-parent-seal-observations") (lean := "Hydra.Controller.ShardAuthority.IetsCoverage.Manifest.unsatisfied_refuses_certificate, Hydra.Controller.ShardAuthority.IetsCoverage.Manifest.unsatisfied_none_iff, Hydra.Controller.ShardAuthority.Sealing.Observation.lookup_unsatisfied_unknown")
A fixed manifest and inventory yield exactly one of two results — a positive certificate or an unmet requirement. Only complete settlement and exact replay against physical receipts permit terminal failure with request and citations. Unavailable, misrouted, incomplete or over-budget reads defer. Lookup retains positives and leaves omissions unknown.
:::

:::theorem "iets-worker-inventory-coverage" (parent := "shard-discovery-implementation") (uses := "iets-shard-placement, absence-requires-coverage") (lean := "Hydra.Evaluator.IetsInventory.decode, Hydra.Evaluator.IetsInventory.decodeCollector, Hydra.Evaluator.IetsInventory.Frame.excludes_elim, Hydra.Evaluator.IetsInventory.Frame.coverage_sound")
Missing path, scalar and recursion-hidden derivation produced identical public `eval-jobs` streams and successful exits. Private branch inventories bind producer and segmented query. At split depth each lists only assigned children. Assuming faithful enumeration, covered omissions identify a missing next edge. Out-of-slice omissions, uninspected listed children and diagnostics establish no exclusion.
:::

Run `python3 lean-tests/control/IetsInventoryProbe.py IETS .lake/iets-inventory` with the pinned executable. Check those observations with `lake env lean --run lean-tests/compute/IetsInventory.lean .lake/iets-inventory`.

Optional `iets-with-branch-inventory` patches the pin. `--emit-branch-inventory` checks the worker path against the outstanding branch command and exports versioned JSONL through the shared emitter. Lean compares partition geometry and trusts the journal resolver for attribution. Probe with `--collector`. Requires worker traversal without aggregate rewriting.

## Checking mixed and overlapping inventories

:::definition "iets-mixed-inventory-journal" (parent := "shard-discovery-implementation") (uses := "iets-worker-inventory-coverage, shard-parent-seal-observations") (lean := "Hydra.Evaluator.IetsInventoryJournal.capture, Hydra.Evaluator.IetsInventoryJournal.replay, Hydra.Evaluator.IetsInventoryJournal.Sealed.project, Hydra.Evaluator.IetsInventoryJournal.Projection.omission")
One ordinal sequence preserves original job, diagnostic and inventory bytes. Replay checks attempt, profile binding and embedded managed attribution. Projection requires successful exit, exclusive terminal count and unique consistent paths. Exclusion follows inventories to a covered missing edge. Missing or diagnostic ancestors and out-of-slice omissions leave it unresolved.
:::

:::definition "iets-live-inventory-capture" (parent := "shard-discovery-implementation") (uses := "iets-mixed-inventory-journal, iets-report-stream") (lean := "Hydra.Evaluator.Iets.runRaw, Hydra.Evaluator.IetsInventoryLive.prepare, Hydra.Evaluator.IetsInventoryLive.capture")
Before spawn bind journal authority, attempt, executable, exact arguments, partition and attested context. Reject traversal overrides. The serial reader commits mixed rows including terminators. Matching retries recover the attempt. Changing any binding field, including authority, prevents reuse. Budget exhaustion leaves the prefix open.

Deployment supplies trusted collector and attests inputs and environment. This direct owned-process path needs further correspondence for managed execution or web exclusion claims.
:::

:::definition "iets-mixed-profile-admission" (parent := "shard-discovery-implementation") (uses := "iets-live-inventory-capture, durable-evaluation-operation-attribution") (lean := "Hydra.Evaluator.IetsInventoryProfile.ofDescriptor, Hydra.Evaluator.IetsInventoryProfile.Mode.executionReader, Hydra.Evaluator.Profiles.Service.start, Hydra.Controller.RemoteEvaluationWork.Descriptor.create, Hydra.Controller.RemoteEvaluationWork.settle")
Versioned direct mixed profiles fix authority and partition. Grants bind profile bytes and token. Launch follows matching begin. Terminal probes count leading inventory at ordinal zero even after lost Start replies. Check terminal attribution before quiescence policy. Ordinary decoding persists. Managed and direct mixed modes use distinct envelopes.
:::

:::theorem "iets-mixed-inventory-observations" (parent := "shard-discovery-implementation") (uses := "iets-mixed-inventory-journal") (lean := "Hydra.Evaluator.IetsInventoryJournal.Sealed.rows_count, Hydra.Evaluator.IetsInventoryJournal.Sealed.row_identity, Hydra.Evaluator.IetsInventoryJournal.Omission.sound")
Replay preserves exactly the terminal row count, physical ordinals and resolved producer. Each exclusion cites a retained inventory whose same-invocation interpretation implies a missing edge. SQLite tests patched output, retention, replay bounds, partial slices and refusal of foreign managed attempt or source. Default web requirements remain finite positives.
:::

After the collector probe, run `lake env lean --run lean-tests/compute/IetsInventoryJournal.lean SQLITE .lake/iets-inventory.sqlite3 .lake/iets-inventory` with the pinned SQLite executable.

:::theorem "iets-finite-discovery-coverage" (parent := "shard-discovery-implementation") (uses := "iets-mixed-inventory-observations, absence-requires-coverage") (lean := "Hydra.Evaluator.IetsInventoryJournal.Projection.answer, Hydra.Evaluator.IetsInventoryJournal.Projection.answer_row, Hydra.Evaluator.IetsInventoryJournal.Projection.discovery, Hydra.Evaluator.IetsInventoryJournal.Sealed.cover, Hydra.Evaluator.IetsInventoryJournal.Sealed.cover_sound")
For a finite list of segmented names, first require a successful projection of the complete mixed journal. Each requested name needs an exact job row or a cited missing edge in the worker’s slice. Assume one input tree in which the requested positive rows describe real jobs, the cited slices faithfully enumerate their children and each requested job requires every edge on its path. Then the ordinary discovery lookup agrees with that tree on the requested names.

The collector fixture lists the scalar `literal.dot` under `nested` without reporting a job. Its membership remains unresolved. The separate segments `literal` and `dot` encounter a missing edge on the owning slice. Removing the nested inventory in SQLite preserves two positive answers but blocks a request that also needs the missing edge. A late fatal diagnostic or unsuccessful exit blocks certification even when all requested jobs appeared earlier.

The deployment still has to establish the common input and the worker observations. The collector disables aggregate rewriting in this mode. The check says nothing about unlisted dependencies or aggregate constituents.
:::

:::theorem "iets-overlapping-inventory-agreement" (parent := "shard-discovery-implementation") (uses := "iets-worker-inventory-coverage, iets-mixed-inventory-journal, scoped-membership-agreement") (lean := "Hydra.Evaluator.IetsInventory.Frame.agrees_iff_eqOn, Hydra.Evaluator.IetsInventory.Frame.pairwise_agrees_iff_exists_represents, Hydra.Controller.ShardAuthority.Sealing.replayWith, Hydra.Controller.ShardAuthority.IetsRun.Config.replayChildren")
For one segmented branch, finite pairwise comparison checks membership on every overlap. All comparisons pass iff one child set realizes the covered slices. Frames come from complete replays checking settled producer and source. Disjoint split slices may differ. Web omissions remain unknown.

SQLite tests agreement, disjoint root slices and contradictory complete journals. Contradiction blocks certification despite sufficient finite positives.
:::

:::theorem "iets-inventory-positive-consistency" (parent := "shard-discovery-implementation") (uses := "iets-worker-inventory-coverage, canonical-shard-report-citation") (lean := "Hydra.Evaluator.IetsInventory.Frame.compatibleWithJob_iff, Hydra.Evaluator.IetsInventory.Frame.compatibleWithJob_of_tree, Hydra.Controller.ShardAuthority.IetsRun.Config.replayChildren")
A job ends traversal. Branches at or below it conflict, as do covered ancestor omissions along its path. Check all first citations, including superseded and unrequested jobs. Conflict blocks certification without deleting citations.

SQLite tests leaf versus branch and convergent replacement inventories omitting a retained job. Inventory-only comparison misses both. Deployment must justify effective inputs and one common tree even after compatibility checks.
:::

:::theorem "iets-inventory-ancestor-consistency" (parent := "shard-discovery-implementation") (uses := "iets-worker-inventory-coverage, iets-mixed-inventory-observations") (lean := "Hydra.Evaluator.IetsInventory.Frame.excludes_elim, Hydra.Evaluator.IetsInventory.Frame.coverage_sound, Hydra.Controller.ShardAuthority.IetsRun.Config.replayChildren")
Each descendant branch requires every edge to it. Across settled journals check exact segmented prefixes for covered ancestor omissions. Absent or out-of-slice ancestor evidence leaves membership unresolved.

Faithful complete static capture retains ancestors because the patched collector emits them before scheduling children. SQLite also admits sequences missing ancestors. A cross-journal covered omission then blocks certification with or without finite positives. Unrelated early registration and citation survive. Controls include unobserved ancestors and out-of-slice omissions.
:::

:::theorem "iets-closed-report-tree" (parent := "shard-discovery-implementation") (uses := "iets-cited-discovery, iets-mixed-inventory-observations") (lean := "Hydra.Evaluator.IetsInventory.Frame.Represents.mem_iff, Hydra.Evaluator.IetsInventoryJournal.Sealed.reportTree, Hydra.Evaluator.IetsInventoryJournal.Sealed.reportTree_sound")
For a completed single-chunk journal, require a successful projection, an indexed root and a matching row at every child of every recorded branch. Assume the cited reports are correct leaves of one traversal, its cited branches enumerate their actual children and carry no report themselves, and every expected report requires the edges along its path. Following those edges from the root yields the exact job or diagnostic at every segmented report name. In the other direction each returned answer has a cited row. This gives equality of the entire report function without assuming that every expected report was emitted.

In the pinned Iets source, `src/jobs/mod.rs` selects Job, Recurse or Skip in `node`. A scalar or a branch pruned by the recursion policy can produce Skip. The worker in `src/jobs/collector.rs` replies with a control acknowledgement for Skip. The collector patch in `packaging/patches/iets-branch-inventory.patch` emits an inventory for a matched branch command. A listed child with no observation therefore blocks closure. A diagnostic remains a leaf of the reported traversal. It supplies no job absence below a failed evaluation.
:::

The pinned `IetsInventoryProbe.py` and SQLite replay accept a tree containing a job, a named diagnostic and an aggregate below a nested branch. Removing the root, nested inventory or aggregate row preserves the sibling job but blocks closure. A complete slice of a two-worker split also fails. Changing the aggregate’s named constituent from that sibling to a missing name leaves the ordinary reports unchanged. Iets gates `extract_constituents` on the constituents option, which the patched inventory collector rejects.

:::theorem "iets-partition-report-tree" (parent := "shard-discovery-implementation") (uses := "iets-closed-report-tree, iets-overlapping-inventory-agreement, iets-inventory-ancestor-consistency") (lean := "Hydra.Evaluator.IetsInventoryJournal.partitionTree, Hydra.Evaluator.IetsInventoryJournal.partitionTree_roster, Hydra.Evaluator.IetsInventoryJournal.partitionTree_sound")
For a static partition, pin one ordered roster of producers. Require a successful mixed journal for each chunk, matching the authority, attempt and exact binding. No authority and attempt pair can recur. Suppose these producers observe one immutable traversal. Each cited report is a true leaf, each cited inventory faithfully describes its slice of a branch, and each report requires the edges on its path. Then a successful check gives exactly the traversal’s named reports across all projections, including diagnostics.

This decides whether a report occurs. A diagnostic at a prefix leaves job membership below it unresolved. Refusing whole-tree coverage preserves individual finite answers. The operator must authenticate the assignments, journal histories and effective inputs. The check does not seal a parent, reconcile prior assignments or recover aggregate membership.
:::

:::proof "iets-partition-report-tree"
Check the root and every listed child in the union of segmented indices. Compare overlapping inventories and test every observed prefix, including reports from peers that stop descent. At a branch immediately before the split require an inventory for every chunk. For each edge on the way to an expected report, use its owner’s slice there and any complete frame elsewhere. Induction reaches an indexed report. Conversely each projected answer cites a retained row.

The patched collector probe compares a single run with both pieces of the same expression. SQLite replay distinguishes `["literal.dot", "leaf"]` from `["literal", "dot", "leaf"]`. Removing an explicitly empty slice leaves all reports but prevents closure. Swapping chunks, substituting another attempt with identical bytes, failing one producer or adding a locally accepted job beneath another shard’s diagnostic also prevents closure.
:::

:::theorem "iets-unrestricted-discovery-coverage" (parent := "shard-discovery-implementation") (uses := "iets-discovery-refinement, durable-shard-runtime-refinement, iets-mixed-inventory-observations, iets-live-inventory-capture, iets-overlapping-inventory-agreement, iets-inventory-positive-consistency, iets-inventory-ancestor-consistency, iets-closed-report-tree, iets-partition-report-tree") (tags := "open-obligation")
*Open obligation.* Establish unreported-name coverage under one effective input. Direct opt-in capture retains matched same-run inventories. Authenticate worker configuration, source closure and resolved inputs. Beyond the {bpref "iets-closed-report-tree"}[closed report tree], account for unresolved ancestors, skipped nodes and aggregate membership. The {bpref "iets-controlled-inventory-launch"}[controlled collector] fixes the client settings for self-contained raw input. Unqualified profiles can still inherit different fetch policies.
:::

:::theorem "shard-checkpoint-freshness" (parent := "shard-discovery-implementation") (uses := "sqlite-shard-joint-checkpoint") (lean := "Hydra.Controller.ShardAuthority.Delegation.Joint.command_unused, Hydra.Controller.ShardAuthority.Delegation.Joint.report_unused, Hydra.Controller.ShardAuthority.Delegation.Joint.command_authority, Hydra.Controller.ShardAuthority.Delegation.Joint.report_effect, Hydra.Controller.ShardAuthority.SQLite.read_checked")
A successful roster-bound SQLite checkpoint read supplies fresh command IDs and physical publication addresses at every prefix of the decoded history. A refusal consumes its command ID. A replacement’s publication has its own address even when it returns the original citation. Restoring the prefix cannot have installed a receipt at the next address.

For {bpref "shard-joint-recovery"}[joint recovery], compare each successful command with the policy and frontier at its position, including the partition check for settlements. The reader tracks the last successful claim on each shard until replacement, settlement or abandonment. Given those command comparisons, the submitting worker and epoch hold authority in the restored frontier at each publication. The returned citation may still name a superseded worker. Under the same parent, authentic input evidence, scope membership and agreement with the first citation then imply the joint history check.
:::

The SQLite query joins both kinds of history entry to their retained receipts under one parent. It compares counts and checks each canonical report against the earliest publication of its name. The reader checks physical key fields and rejects repeated decoded keys. In `ShardRestart.lean`, deleting either side of a receipt, duplicating a key, reversing the first two publications of one job or changing its canonical citation blocks recovery. Moving a submission before its claim, past replacement or past settlement also fails. Exact retries leave all fifteen entries unchanged. Removing an event together with its receipt or reordering independent refusals can still pass. Deployment must protect the order and completeness of the stored history.

:::theorem "durable-shard-runtime-refinement" (parent := "shard-discovery-implementation") (uses := "durable-shard-delegation, iets-replacement-binding, sqlite-recorded-shard-check, checked-shard-citation, shard-report-realization-materialization, shard-parent-seal-observations, shard-checkpoint-decision, shard-checkpoint-citation, shard-checkpoint-freshness, sqlite-static-shard-recovery, protected-shard-reconciliation") (tags := "open-obligation")
*Open obligation.* Refine concurrent SQLite acceptance, settlement and sealing to guarded discovery across restart and lost replies. Bind journal identities to authorities. Establish common inputs and context across configuration, environment, options and store resolution. Require coherent coverage across replacements and cross-shard ancestor diagnostics. Preserve every required selection through replay. SQLite and NixOS fixtures cover particular inputs and policies.
:::

## Resuming shards through the gateway

:::definition "web-shard-orchestration" (parent := "shard-discovery-implementation") (uses := "iets-durable-replay-checkpoint, iets-finite-request-observations, realization-registration-replay") (lean := "Hydra.Web.Jobsets.Sharded.coordinate, Hydra.Web.Jobsets.Sharded.evaluation")
Static partitions reuse durable triggers and realization registration. Retain plan, token, exact child attempts and first-positive origins. Restart reconstructs the plan, reopens child journals and recovers registrations without waiting for all shards. Terminal status needs the exact parent seal. Finite positives establish no unrestricted absence.
:::

:::definition "web-shard-listener-reattachment" (parent := "shard-discovery-implementation") (uses := "web-shard-orchestration, iets-journal-route-binding") (lean := "Hydra.Web.Jobsets.ShardConfig.Plan.resolve, Hydra.Web.Jobsets.ShardConfig.Plan.resolve_preserves_producer, Hydra.Web.Jobsets.Sharded.coordinate, Hydra.Web.Jobsets.Sharded.resolve, Hydra.Web.Jobsets.Sharded.openJournal, Hydra.Web.Jobsets.Sharded.reattach, Hydra.Evaluator.Profiles.Opening, Hydra.Web.Jobsets.EvaluationAdmission.Producer.checkOpen")
Resolve readers by retained authority, profile and artifact origin with current parallelism. Only the commissioned address can submit a fresh Start for that assignment. At a new address the gateway reads from ordinal zero with a one-report limit. A valid page for the retained attempt and source gives a journal observation. An original Start reply carries admission evidence separately. A reserved moved opening checks the original grant before reading. A missing attempt or mismatched source leaves the run pending.

Existing encodings keep address and parallelism. New triggers record current routes. Reattachment assumes journal continuity. Moving unstarted work, replacing authority and fencing obsolete launch routes require coordination.
:::

:::definition "web-shard-replacement" (parent := "shard-discovery-implementation") (uses := "web-shard-listener-reattachment, iets-replacement-binding, numbered-iets-attempt-injectivity, shard-report-replacement-cut") (lean := "Hydra.Web.Jobsets.ShardConfig.Reassignment, Hydra.Web.Jobsets.Sharded.coordinate, Hydra.Controller.ShardAuthority.Replacement.claim")
For an ordinary unreserved partition the operator can name a pending invocation, chunk, expected assignment epoch, previous authority and protected target. The gateway checks the live placement against the retained input, profile, artifact origin and partition. It reconstructs the previous worker identity before a fresh comparison. The original assignment may exist before any Start. Each successful comparison advances one open scope independently. The new attempt keeps the invocation and takes number `chunk + expectedEpoch * count + 1`.

The authority fences fresh reports and terminal commands by assignment. A stale terminal refusal has its own operation. Compatible answers recover the first citation including its original ordinal and realization key. In `ShardOpening` the second producer conflicts, the first listener remains reachable and the third producer completes the same parent. Unreported names still require coverage.

A failed read grants no permission to replace. Operators must supply capacity, reserve the invocation namespace at each target and maintain the same effective inputs and journal histories. Publication fencing leaves process quiescence and physical Start routing to the deployment. The {bpref "durable-shard-runtime-refinement"}[concurrent refinement] remains open.
:::

:::theorem "web-shard-page-opening" (parent := "shard-discovery-implementation") (uses := "web-shard-listener-reattachment, remote-evaluation-page-exchange, runtime-page-delivery") (lean := "Hydra.Web.Jobsets.Sharded.resolved, Hydra.Web.Jobsets.Sharded.moved, Hydra.Web.Jobsets.Sharded.moved_success, Hydra.Web.Jobsets.Sharded.crossed, Hydra.Web.Jobsets.Sharded.Exchange, Hydra.Web.Jobsets.Sharded.observed, Hydra.Web.Jobsets.Sharded.rejected, Hydra.Web.Jobsets.Sharded.empty_running, Hydra.Web.Jobsets.Sharded.unknown, Hydra.Web.Jobsets.Sharded.interrupted, Hydra.Web.Jobsets.Sharded.same_opening, Hydra.Web.Jobsets.Sharded.distinct_histories")
A successful moved opening matches the exact request and attributed binding, passes the supplied guard, and gets its evidence from one checked page exchange. A matching empty page with no seal still supplies that observation. Unknown attempts leave the session unavailable, and interrupted reads preserve its cursor for retry. A malformed response can complete the raw exchange and fail the page checks. For the same attempt and expected source, readers producing the same decoded reply give the same opening result when their IO states are hidden. Different histories can each pass the opening probe, so deployments still need continuity evidence.
:::

:::theorem "web-shard-opening-consistency" (parent := "shard-discovery-implementation") (uses := "web-shard-page-opening") (lean := "Hydra.Web.Jobsets.Sharded.preservesOpening, Hydra.Web.Jobsets.Sharded.preservesOpening_iff, Hydra.Evaluator.JournalAuthority.Reader.reader_checkPages, Hydra.Web.Jobsets.Sharded.checked_page")
At the retained attempt and source, every reread at zero must preserve the first observed physical row and its exact bytes. An observed seal fixes the count and raw outcome on subsequent pages. The check allows an initially empty open journal to grow. A successful guarded page on a protected route is exactly the result of the original authority's read followed by a successful check on that page.
:::

:::definition "web-shard-opening-replay" (parent := "shard-discovery-implementation") (uses := "web-shard-opening-consistency, shared-shard-evaluator-admission") (lean := "Hydra.Web.Jobsets.EvaluationAdmission.Producer.checkPages")
For one moved shard connection the gateway applies this check before streaming each page and during the reservation's terminal recheck. The `ShardOpening.lean` fixture copies a protected SQLite journal after begin. Under the same authority, operation and attempt, a conflicting first row or seal blocks delivery from the conflicting page. A contradiction during settlement leaves the slot held. Matching pages, new reports after an empty opening and a later seal still allow dispatch.

Earlier effects survive a later conflict. Other connections, unobserved rows and whole-attempt execution still need independent evidence.
:::

:::theorem "protected-shard-page-history" (parent := "shard-discovery-implementation") (uses := "web-shard-page-opening, runtime-page-delivery") (lean := "Hydra.Evaluator.Remote.PageHistory.served_iff, Hydra.Evaluator.Remote.PageHistory.monotone, Hydra.Evaluator.Remote.PageHistory.missing_seal, Hydra.Evaluator.Remote.PageHistory.replay_prefix, Hydra.Evaluator.Remote.PageHistory.replay_complete, Hydra.Web.Jobsets.Sharded.protected_opening, Hydra.Web.Jobsets.Sharded.opening_after_replay")
Interpret each raw observation as a read of one served snapshot for the exact attempt and source. At a common protected cut, replay preserves every previously covered report byte in order across promotion. If the terminal marker is covered too, completion preserves the exact journal and outcome. The actual moved opening can be paired with a first-page view of that logical snapshot. A copied journal that agrees on page zero can still diverge on a later row, so the probe needs independent evidence for the history it serves.
:::

:::definition "web-mixed-shard-orchestration" (parent := "shard-discovery-implementation") (uses := "web-shard-orchestration, iets-mixed-profile-admission, iets-required-job-paths, iets-mixed-inventory-observations, iets-overlapping-inventory-agreement, iets-inventory-positive-consistency, iets-inventory-ancestor-consistency") (lean := "Hydra.Web.Jobsets.ShardConfig.Plan, Hydra.Controller.ParallelEvaluation.readerFor, Hydra.Controller.ParallelEvaluation.Row.report?, Hydra.Controller.ShardAuthority.IetsRun.Config.replayChildren, Hydra.Controller.ShardAuthority.IetsRun.selectedJobs, Hydra.Controller.ShardAuthority.IetsRun.mem_selectedJobs, Hydra.Evaluator.IetsInventoryJournal.inspectCompleted, Hydra.Evaluator.IetsInventoryJournal.checkStructure")
Optional static `inventoryRowLimit` selects mixed profiles. Paging and settlement count every row. Callbacks and positive rereads preserve physical ordinals across inventories. Recovery retains mode, token, profile and grant. Absence of the option preserves ordinary encoding.

On a new seal, each retained segmented selection goes to its owning chunk. Success requires a job at every selected path in the same completed replay used for the child citation. Overlapping inventories, descendant branches and retained positives must agree. Contradictions block closure while preserving early registrations. A coherent replay missing a selection can still close as unsatisfied. Web lookup leaves unreported names unknown.

The gateway checks explicitly selected jobs. The caller must establish which aggregate members to include. Deployment must bind the physical journals and their reports to one effective input. A previously committed seal replays without a fresh check.
:::

:::definition "web-shard-inventory-audit" (parent := "shard-discovery-implementation") (uses := "web-mixed-shard-orchestration, iets-partition-report-tree, shard-parent-seal-observations, protected-shard-page-history") (lean := "Hydra.Web.Jobsets.RemoteConfig.auditShardInventory, Hydra.Web.Jobsets.DurableReceipt.lookup, Hydra.Web.Jobsets.Sharded.auditPartition, Hydra.Controller.ShardAuthority.Sealing.observeExisting, Hydra.Controller.ShardAuthority.IetsRun.Config.auditExisting, Hydra.Controller.ShardAuthority.IetsRun.Service.auditPartition")
Run `nix run .#hydra-web -- --audit-shard-inventory CONFIG PROJECT JOBSET TRIGGER` for a successful static mixed trigger in the ordinary SQLite registry. Use the original plan with provisioned evaluator journal authorities. Listener addresses and parallelism may change. The command reads the existing trigger and settled parent through read-only connections. It starts no listener or producer and allocates no work.

The retained launch, operation and chunk determine the expected journal binding. Replay each assigned journal from zero through its terminal within the configured limits. Match the finite receipt’s child citations and physical positives. Require every first positive, even from a superseded assignment, to occur with the same normalized fact. Then check the whole partition. Success prints `runId` and `reports` containing `chunks`, `jobs` and `diagnostics`. Failure exits nonzero without an answer. Neither result changes web membership or the existing seal.

At `b9612c291` the x86-64 Linux guest ran the packaged `hydra-web-gateway --audit-shard-inventory` against two protected evaluator journals. The left job had already built while the right producer waited. The audit withheld an answer until settlement. With the serving gateway stopped, it reported two chunks, two jobs and one diagnostic. The early realization request and citation survived every audit. See the {ref "check-open-producer"}[guest checks].

This is a fresh observation. Protect the registry, routes, source and journal histories against replacement. A copied identity with the same count and positive facts can conceal changed diagnostics or inventories. A skipped child leaves coverage unavailable. A diagnostic does not certify missing jobs below it. The collector does not recover aggregate constituents.
:::

:::theorem "web-shard-runtime-refinement" (parent := "shard-discovery-implementation") (uses := "web-shard-orchestration, shared-shard-evaluator-admission, web-shard-opening-replay, protected-shard-page-history, protected-journal-prefixes, durable-shard-runtime-refinement, web-shard-inventory-audit") (tags := "open-obligation")
*Open obligation.* Relate gateway retries, partition claims and evaluator calls to exact parent and child histories. Placement stays fixed per run. {bpref "shared-shard-evaluator-admission"}[Shared admission] accounts for admitted producers. Dynamic replacement needs fencing and accounting for prior and overlapping work. Settlement requires whole-attempt execution evidence.
:::

# Evaluator admission and report processing
%%%
tag := "evaluation-dispatch-adapters"
%%%

## Reserved remote evaluation

:::group "evaluation-admission-implementation"
Remote evaluation admission
:::

:::definition "reserved-remote-evaluation" (parent := "evaluation-admission-implementation") (uses := "atomic-reservation-and-grant, evaluation-dispatch-work, durable-evaluation-operation-attribution, start-operation-correlation, evaluation-settlement-evidence") (lean := "Hydra.Controller.RemoteEvaluationWork.Descriptor.create, Hydra.Controller.RemoteEvaluationWork.begin, Hydra.Controller.RemoteEvaluationWork.settle, Hydra.Controller.RemoteEvaluationWork.Endpoint, Hydra.Evaluator.ExecutionDecoder, Hydra.Evaluator.IetsInventoryProfile.executionDecoder, Hydra.Evaluator.Remote.PayloadDecoder.reader, Hydra.Controller.RemoteEvaluationWork.settleWith, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.settleWith")
One immutable attempt descriptor can span placement, grant and launch. Check original grant and current held dispatch before Start. Reassignment can race the Start call and reply loss can hide it. The charge survives both. Prefix reads proceed independently. Resolution and release require the exact attributed marker and a policy-backed quiescence observation. A quiescent predecessor releases only its own hold. Stale outcomes leave current decisions unchanged. Empty journals cannot exclude delayed launch.

Ordinary settlement accepts an adapter’s decoders for report and terminal payloads. The checked reader fixes authority, attempt, source, ordinals and terminal count. The adapter interprets the outcome and a separate policy confirms whole-attempt quiescence. The scheduler passes the same profile decoder to settlement, the reread after a prelaunch receipt and the predecessor check during replacement. The gateway selects that decoder for direct evaluations. The decoder must validate physical rows, marker counts and embedded execution identity. A valid marker cannot rescue a malformed row.

Lean callers of `settle`, `NamedCapacity.settle`, `NamedCapacity.settleSuperseded` and the named evaluation consumer now supply an `ExecutionDecoder` first. Import `HydraEvaluation.IetsInventoryProfile` and pass `IetsInventoryProfile.executionDecoder` for the ordinary and mixed journal formats.
:::

:::definition "named-capacity-evaluator-dispatch" (parent := "evaluation-admission-implementation") (uses := "reserved-remote-evaluation, sqlite-named-capacity-ledger") (lean := "Hydra.Controller.RemoteEvaluationWork.NamedCapacity.interpret, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.begin, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.settle")
In a named scope, derive journal and Start arguments from the prepared grant’s work. Receipt and current dispatch checks compare full binding including demand. Settlement uses that grant’s assignment, original call and attributed marker at the quiescence boundary.

Native fixture — charge before Start, lose grant and Start replies, recover the same running attempt independently. Reject changed demand on receipt lookup and changed dispatch before launch. Reports precede exit. Charges survive sealing until positive quiescence. Exact settlement replay preserves release.

The {bpref "headless-named-evaluation-consumer"}[headless consumer] reads grants from the packaged queue used by the {bpref "web-named-queue"}[scheduled gateway]. Other modes retain separate policies.
:::

:::definition "headless-named-evaluation-consumer" (parent := "evaluation-admission-implementation") (uses := "named-capacity-evaluator-dispatch, headless-named-capacity-admission, held-grant-rounds") (lean := "Hydra.Controller.DurableQueue.SQLiteCursor.openEvaluationSweep, Hydra.Controller.NamedEvaluationConsumer.run")
`hydra-scheduler execute-evaluations` scans initialized queue storage for charged calls within the evaluation range. Its {bpref "held-grant-rounds"}[roster-scoped cursor] advances past unavailable work and wraps. It grants no permission. Multiple consumers can retry the same attributed Start.

Check each held receipt against its route. Open attempts require fresh exact dispatch before Start. Restart reuses grant, attempt and token. Successors need fresh attempts. Verified sealed predecessors can settle after positive quiescence. Independent {bpref "named-report-checkpoint"}[report sweeps] can read positives during capture and after settlement.

* Ordinary preparation rejection — trust no start. Reserved cancellation needs a {bpref "prelaunch-receipt"}[receipt].
* Managed — require retained whole-process evidence.
* Direct — trust success only by explicit policy covering all work. Failure or missing observation keeps the charge.
:::

### Sealing an unused attempt and dispatching a replacement

:::definition "prelaunch-receipt" (parent := "evaluation-admission-implementation") (uses := "prelaunch-authority, prelaunch-omissions, durable-evaluation-operation-attribution") (lean := "Hydra.Evaluator.Journal.Prelaunch, Hydra.Evaluator.Journal.PrelaunchResult, Hydra.Evaluator.Prelaunch.Request.validate, Hydra.Evaluator.Prelaunch.encodedOutcome, Hydra.Evaluator.Prelaunch.apply")
Atomically bind and seal an unused attempt against producer admission at the same authority. Fresh seal or exact replay proves this operation won. Ordinary bindings remain occupied even with zero reports and identical terminal bytes. Changed decisions and conflicts authorize nothing. Protect provenance, binding and terminal together.
:::

:::theorem "prelaunch-request-identity" (parent := "evaluation-admission-implementation") (uses := "prelaunch-receipt") (lean := "Hydra.Evaluator.Prelaunch.Request.eq_of_source, Hydra.Protocol.EvaluationPrelaunch.apply_validated")
Attempt and attributed source determine a validated request. Application passes both and the exact encoded terminal to the operation. Journal access control remains external.
:::

:::definition "prelaunch-journals" (parent := "evaluation-admission-implementation") (uses := "prelaunch-receipt, prelaunch-promotion") (lean := "Hydra.Evaluator.SQLiteJournal.prelaunch, Hydra.Evaluator.PostgresJournal.prelaunch")
SQLite transacts on attempt and provenance together. PostgreSQL uses a unique attempt key and inline provenance. Both preserve ordinary seals. Copying only reports, source and terminal can change replay to occupied despite identical pages. {ref "prelaunch-checks"}[Recovery and promotion tests] assume controlled writers. Protect decisions in one writable history before acting.
:::

:::definition "retained-prelaunch-readback" (parent := "evaluation-admission-implementation") (uses := "prelaunch-journals, prelaunch-dispatch") (lean := "Hydra.Evaluator.SQLiteJournal.readPrelaunch?, Hydra.Evaluator.SQLiteJournal.openPrelaunchReader, Hydra.Controller.NamedEvaluationConsumer.Route.prelaunchJournal")
With an opt-in local journal, the named SQLite consumer can recover an already committed refusal while the evaluator listener is offline. It checks the protected identity, exact source and terminal, provenance, and absence of reports in a read transaction. The scoped reader can reread only that refusal. Existing supersession checks confirm the exact held grant and later winner before release.

The journal must expose the same retained history. An ordinary identical marker lacks prelaunch provenance. A missing receipt or unavailable lookup leaves recovery to the protected endpoint. A conflicting local observation leaves the hold charged.
:::

:::theorem "authority-indexed-evaluator" (parent := "evaluation-admission-implementation") (uses := "journal-authority-binding, reserved-remote-evaluation, prelaunch-receipt") (lean := "Hydra.Controller.RemoteEvaluationWork.Protected, Hydra.Evaluator.JournalAuthority.Reader, Hydra.Evaluator.JournalAuthority.Receipt, Hydra.Controller.RemoteEvaluationWork.Checked, Hydra.Controller.RemoteEvaluationWork.Checked.bound_of_protected")
Required protection or a reserved authority name forces every checked route to carry that exact protected endpoint. Reader, Start receipt and prelaunch receipt share its type index. Legacy routes cannot satisfy it.

Start followed by a read on another identical journal can satisfy ordering. Composition requires matching indices. The adapter still owes authentic history and request correlation.
:::

:::definition "protected-evaluator-rpcs" (parent := "evaluation-admission-implementation") (uses := "authority-indexed-evaluator, evaluation-recovery-wrong-authority") (lean := "Hydra.Controller.RemoteEvaluationWork.Endpoint.grpc, Hydra.Controller.RemoteEvaluationWork.Endpoint.grpcProtected, Hydra.Controller.RemoteEvaluationWork.Protected.grpc, Hydra.Evaluator.Grpc.Start.startAtAuthorityOn, Hydra.Evaluator.Grpc.Endpoint.responseBefore, Hydra.Evaluator.Grpc.readerAtAuthority")
Protected Start, page and chunk requests carry expected identity even during historical gateway polling. Check identity before admission and on reply. Mid-report listener replacement requires the same authority.

Qualified Start and Prelaunch use the {bpref "native-grpc-endpoints"}[bounded unary client]. Connection byte budget plus a final completion step permits more than 200 fragmented reads within deadline and byte limit. Ordinary Start retains its client.

Ordinary routes refuse reserved identities even when reachable. Protected listeners refuse ordinary Start and permit ordinary reads. Trust wiring and codec for attribution. Indices cannot authenticate servers or detect journal copies.
:::

:::definition "prelaunch-grpc" (parent := "evaluation-admission-implementation") (uses := "prelaunch-request-identity, evaluation-prelaunch-session, protected-evaluator-rpcs") (lean := "Hydra.Evaluator.Grpc.Start.register, Hydra.Evaluator.Grpc.Start.handlerFor, Hydra.Evaluator.Grpc.Start.prelaunchOn, Hydra.Evaluator.Profiles.Service.profileBinding?, Hydra.Transport.Grpc.unaryBody")
Opt-in Prelaunch requires one canonical uncompressed request in generated field order carrying authority, attempt, profile binding and token. Listener checks provisioned identity and profile. Caller checks binding echo and disposition. Encoding constraints are adapter-specific.

Exact retry handles reply loss subject to listener and profile availability. Identical names can hide unrelated histories. Restrict access to controllers authorized for supersession.
:::

:::definition "prelaunch-dispatch" (parent := "evaluation-admission-implementation") (uses := "headless-named-evaluation-consumer, prelaunch-grpc, prelaunch-journals, evaluation-prelaunch-race") (lean := "Hydra.Completion.ResourceReservation.Store.winnerWhileHeld, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.settleSuperseded, Hydra.Controller.NamedEvaluationConsumer.Route.enablePrelaunch, Hydra.Controller.NamedEvaluationConsumer.advance, Hydra.Controller.RemoteEvaluationWork.Seal.quiescent")
For an absent entry or reserved cancellation marker, verify original hold and later winner with different operation and authority-attempt pair. Missing dispatch alone is insufficient. Release requires winning receipt, matching zero-report reread and stale resolution. Ordinary seals follow termination policy. Ordinary preparation failure using the reserved marker can strand the hold.

Allocate attempts exclusively across grants and registries. All Start calls, including delayed ones, reads and cancellations must reach one protected history. Even identical profile, token and attempt cannot make unqualified Start elsewhere safe.
:::

:::definition "evaluation-replacement-command" (parent := "evaluation-admission-implementation") (uses := "headless-named-evaluation-consumer, protected-evaluator-rpcs, evaluation-recovery-session, evaluation-replacement-grant, evaluation-attempt-freshness") (lean := "Hydra.Controller.NamedEvaluationConsumer.validReplacement, Hydra.Controller.NamedEvaluationConsumer.replace, Hydra.Controller.NamedEvaluationConsumer.replaceFile")
`hydra-scheduler replace-evaluation` checks the headless receipt, hold, assignment and current dispatch. Preserve invocation, claimant, profile and demand with stable effective inputs. Advance attempt and change operation and token. Within one authority, require an open predecessor and unused successor. With an explicit independent authority, require an unused attempt in that journal and keep the predecessor charged even when its journal is unavailable. Atomic grant compares the assignment and charges against the remaining holds. Exact retry recovers the receipt. The consumer rechecks dispatch before Start.

Predecessors may still report. Preserve their charge until separate release evidence. Grant commitment does not recheck that charge. Adjacent differences alone cannot ensure global token uniqueness. Browser selections stay on original grants and are excluded. The {bpref "sqlite-report-admission"}[SQLite sweep] finishes accepted predecessor pages. Automatic selection from a successor remains open.
:::

:::theorem "evaluation-replacement-route-binding" (parent := "evaluation-admission-implementation") (uses := "evaluation-replacement-command, protected-evaluator-rpcs") (lean := "Hydra.Protocol.EvaluationRecovery.validReplacement_at")
After the replacement descriptor comparison passes, protected Start names exactly the designated journal authority. The invocation and profile binding agree with the predecessor. The attempt number increases and both operation identities change. The existing same-authority recovery exchange retains its original journal premise. Global allocation, alternate-journal progress and physical settlement require additional evidence.
:::

## Sharing evaluation capacity across gateways

:::definition "shared-gateway-evaluation" (parent := "evaluation-admission-implementation") (uses := "reserved-remote-evaluation, remote-jobset-registration-recovery") (lean := "Hydra.Web.Jobsets.EvaluationAdmission.openSQLite, Hydra.Web.Jobsets.EvaluationAdmission.Pool.producer, Hydra.Web.Jobsets.EvaluationAdmission.Producer.start, Hydra.Web.Jobsets.EvaluationAdmission.Producer.observeTerminal")
SQLite binds shared producer quota, authority roster and admission policy before triggers, separate from realization reservations. Gateway retries refused placements periodically. Trust direct success or attributed preparation rejection indicating no start. No seal-if-unused recovery. Both managed exit outcomes need {bpref "managed-local-evaluator-join"}[cgroup evidence] for release. Logical termination can coexist with physical charges.
:::

:::definition "postgres-gateway-evaluation" (parent := "evaluation-admission-implementation") (uses := "shared-gateway-evaluation, postgres-routed-transaction") (lean := "Hydra.Web.Jobsets.EvaluationAdmission.postgresPolicy, Hydra.Web.Jobsets.EvaluationAdmission.openPostgres, Hydra.Web.Jobsets.PostgresMode.statement, Hydra.Completion.ReservedPostgres.openEvaluationWith")
Startup transaction fixes separate evaluator namespace, authority roster, slots, lifecycle, writer scope and completion mode. Participants compare policy before triggers. All operations including recovery and settlement use the configured PostgreSQL provider and common evaluator terminal protocol. Preserve journals and execution boundaries across writer changes.
:::

:::theorem "managed-provider-arguments" (parent := "evaluation-admission-implementation") (lean := "Hydra.Evaluator.ManagedIets.Provider.argv, Hydra.Evaluator.ManagedIets.Provider.argv_injective")
For a fixed provider, argument vectors determine ordered options and source. Optionless Iets and `nix-eval-jobs` with one `eval-jobs` argument can coincide on one source. Receipts therefore record provider separately. Executable interpretation remains external.
:::

:::definition "managed-local-evaluator-join" (parent := "evaluation-admission-implementation") (uses := "reserved-remote-evaluation, iets-report-stream, managed-provider-arguments") (lean := "Hydra.Evaluator.Profiles.Profile.managedProvider, Hydra.Evaluator.ManagedIets.capture, Hydra.Evaluator.ManagedIets.execute, Hydra.Evaluator.IetsJournal.decodeObservedTerminal, Hydra.Controller.RemoteEvaluationWork.settle")
Linux binds mode to attributed profile before launch. SQLite quota policy excludes ordinary replicas. `systemd-cgroup-v2` selects Iets unless `nixEvalJobs` specifies another executable. Only Iets prepends `eval-jobs`. Both append `--eval-store daemon --option allow-import-from-derivation false --max-jobs 0` and source after configured options.

A transient service confines the process tree. The trusted helper streams reports to journal callbacks and records provider, executable, actual arguments, exit code and emitted count. Sealing requires matching committed count.

Successful manager acknowledgement of cgroup drain adds independent execution evidence. Readers check attempt and full source including token. Verified count and command exit can yield logical termination despite lost acknowledgement and outstanding charge. Truncation leaves capture open. Daemon work and other external effects need separate accounting.
:::

:::definition "detached-managed-evaluator-capture" (parent := "evaluation-admission-implementation") (uses := "managed-local-evaluator-join, durable-evaluation-operation-attribution") (lean := "Hydra.Evaluator.ManagedIets.Detached.Authority.start, Hydra.Evaluator.ManagedIets.Detached.execute, Hydra.Evaluator.Profiles.Service.start, Hydra.Evaluator.SQLiteJournal.readBeginSource")
Managed v2 delegates capture to an independent systemd service. gRPC submits attempt, profile and token. Capture rechecks provider and executable and owns SQLite begin. Only fresh committed begin authorizes production, even across competing submissions.

The adapter checks for replay using the same database path and authority identity it passes to the transient owner. It checks identity and reads the source in one transaction. A miss permits a separate competing begin, and submission waits for its bounded acknowledgement. Loss leaves capture uncertain. Replacement can recover the attempt and stream while capture continues. Both services check and consume exact private requests via short paths in the protected authority directory, avoiding argument limits. Uncertain submission can strand files. Match helper versions throughout because private commands and receipts encode provider and full arguments. Quota binding fixes v2 evidence interpretation across replacement.
:::

:::definition "postgres-managed-evaluator-capture" (parent := "evaluation-admission-implementation") (uses := "detached-managed-evaluator-capture") (lean := "Hydra.Evaluator.ManagedIets.Detached.startProtected, Hydra.Evaluator.ManagedIets.Detached.executeProtected")
For managed PostgreSQL capture the listener reads the attributed source through its protected handle. A miss sends the service locator, journal identity, epoch and admission budget to an independent owner via a private handoff. The owner reopens the provisioned journal. Only a fresh committed begin authorizes production. A prelaunch decision competes for the same attempt. Loss of the acknowledgement can leave an active producer.

A replacement listener with an empty local directory can observe the committed prefix and replay the exact binding. An open attempt stays open in the absence of a seal. Changing the writer epoch can prevent a late seal while the previous producer continues running. Fence old database primaries independently. Keep the service file, credentials and execution directory private, match executable and profile contents across listeners and allow only the selected journal writers.

The local manager still owns execution. A command receipt can record an exit without a manager join. The separate join archive stays with its owner unless explicitly transferred. Neither listener replacement nor an epoch change releases a charge or authorizes restarting that attempt. Publication repair and managed telemetry remain unavailable on this route.

`ManagedPostgresEvaluator` exercises listener replacement, acknowledgement loss and a writer epoch change against PostgreSQL with a fixture manager. Real manager drainage and PostgreSQL correspondence to the SQLite replay proofs remain separate obligations.
:::

:::theorem "detached-managed-replay" (parent := "evaluation-admission-implementation") (uses := "detached-managed-evaluator-capture, durable-evaluation-operation-attribution") (lean := "Hydra.Evaluator.ManagedIets.Detached.Authority.retained, Hydra.Evaluator.ManagedIets.Detached.Authority.replayed_iff, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Grpc.Owner.retained")
Open a protected handle with the configured SQLite executable, database and journal ID. Suppose nonce generation succeeds and the ensuing read at ordinal zero with limit one returns a page. The detached callback returns at the end of that read, before any handoff. It replays on exact source agreement and reports conflict otherwise. For an attributed source and two valid operation tokens, replay is equivalent to equality of both tokens and of the configured profile binding bytes.

This supplies the retry’s owner premise when the service selects this callback and the prior winner has the observed source. Either a producer or a prelaunch refusal can match. Tie the opening and ordered calls to the deployment, match the journal ID to the retry route and establish continuity of the winning history separately. A missing attempt, failed lookup, fresh handoff and subsequent writes remain outside this result.
:::

:::theorem "detached-owner-begin" (parent := "evaluation-admission-implementation") (uses := "detached-managed-evaluator-capture, detached-managed-replay") (lean := "Hydra.Evaluator.ManagedIets.Detached.Authority.Supplied, Hydra.Evaluator.ManagedIets.Detached.Permits, Hydra.Evaluator.ManagedIets.Detached.Stopped, Hydra.Evaluator.ManagedIets.Detached.Authority.admission, Hydra.Evaluator.ManagedIets.Detached.Authority.sealed")
Two lookups can miss before either capture begins. Suppose the detached owner reads a handoff decoding to the protected request and returns a capture result. It consumes the file, opens that database under the supplied journal ID and calls begin on the recorded attempt with the profile, executable and operation bound into the source.

Replay returns an existing capture. Conflict and begin error return the corresponding failure. In each case the final IO state agrees with handling the begin, attempting acknowledgement on a decision and cleaning up the observer. A sealed result requires a fresh begin even when the acknowledgement fails. A seal can record a failure before launch.

In `ManagedEvalJobs` a manager wrapper blocks the acknowledgement file and holds the winning command. The caller times out and the retry finds the open attempt. Redelivering the handoff returns an existing capture and changing the token gives a conflict. Before the wrapper releases the command, the open attempt has no reports or terminal marker. One report and exit 23 then reach the journal.
:::

Pair the file with the actual submission and protect the receipt publisher. A writer of matching acknowledgement text could claim creation without opening the journal. A copy made before begin could accept the same handoff again under the same ID. Establish a single continuing history, process confinement and charge ownership separately.

:::theorem "managed-command-exit-receipt" (parent := "evaluation-admission-implementation") (uses := "managed-provider-arguments, managed-local-evaluator-join") (lean := "Hydra.Evaluator.ManagedIets.ExitClaim, Hydra.Evaluator.ManagedIets.ExitClaim.Supplied, Hydra.Evaluator.ManagedIets.ExitClaim.Issued, Hydra.Evaluator.ManagedIets.ExitClaim.issued, Hydra.Evaluator.ManagedIets.ExitClaim.observe, Hydra.Evaluator.ManagedIets.ExitClaim.Recorded, Hydra.Evaluator.ManagedIets.ExitClaim.recorded, Hydra.Evaluator.ManagedIets.ExitClaim.Recorded.unique, Hydra.Evaluator.ManagedIets.ExitClaim.attributed")
* Given a handoff that decodes to the claimed command, successful helper execution consumes it, spawns the selected executable with the ordered arguments, forwards lines, waits for that child and writes a new exit receipt with its status and count.
* A successful supervisor check identifies the exact compact receipt read. Assume the protected read delivers that helper's bytes and the JSON codec preserves that record. The two claims then agree on invocation, attempt, source bytes, provider, executable, options, input, directory and command nonce. The checked count and status agree with the helper.
* In `ManagedEvalJobs`, a wrapper substitutes a rival provider with a plausible identical argument vector, a stale count or a different attempt. Each leaves a positive report and no seal. With the receipt intact, command exit 23 and wrapper exit 7 give logical failure without a join. A substituted report with unchanged count can still seal.
* Trust the helper, stream integrity, nonce freshness and directory protection. Connecting this command to a reservation and establishing whole-unit drain, including all charged descendants, remain separate obligations.
:::

:::theorem "managed-command-settlement" (parent := "evaluation-admission-implementation") (uses := "managed-start-recovery, detached-owner-begin, managed-command-exit-receipt, managed-evaluation-marker-binding") (lean := "Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Sent.command")
Take a protected Start sent for an exact named grant. Its reply can be uncertain. Check the same grant and assignment again, then poll ordinal zero with limit one on its protected route. Suppose the decoded profile selects managed execution without inventory partitioning and the attributed page records command success or failure.

The scheduler’s settlement call waits for quiescence when the page lacks a join, even if the route trusts direct success. With a join it proposes the corresponding decision on the original key, claimant and assignment. If resolution returns, it calls release for that key and assignment, even on a stale decision. The two replies remain distinct. An exception can hide effects.

`ManagedEvalJobs` sends Start and reads the journal over loopback gRPC. It supersedes the grant, then compares the detached helper’s marker, phase recording and exit receipt against the protected attempt and command nonce. A manager wrapper withholds its reply after command success. Both holds remain. A nonzero wrapper exit leaves both charged despite a successful journal outcome. With manager confirmation the joined unit matches the sampled command and only the old hold is released.
:::

Pair the calls in order and establish continuity of the grant ledger, journal and manager. The scheduler trusts the journal’s join and does not consult the recording. A fork with the same authority, attempt and source could supply a plausible join for a different unit while the original owner still waits.

:::theorem "managed-evaluator-completion-receipt" (parent := "evaluation-admission-implementation") (uses := "managed-command-exit-receipt, managed-evaluation-phase-replay") (lean := "Hydra.Evaluator.ManagedIets.ExitClaim.completion, Hydra.Evaluator.ManagedIets.ExitClaim.completed, Hydra.Evaluator.ManagedIets.ExitClaim.measured")
Assume the protected supervisor read delivers the helper’s exit receipt and decoding preserves that receipt. A successful completion check identifies the same command, child status and count as the helper’s spawn and wait trace. Manager status zero adds that command’s unit. For the same attempt and nonce, an optional checked phase recording names the same unit and execution occurrence. Sampling never authorizes release.

The manager must cover every consuming descendant. A test wrapper can return zero after the helper exits while a descendant with closed output streams is still running. Protect the handoff, use fresh nonces and establish whole-service drain independently.
:::

:::theorem "managed-evaluator-join-archive" (parent := "evaluation-admission-implementation") (uses := "managed-evaluator-completion-receipt, authority-indexed-evaluator, managed-evaluation-marker-binding") (lean := "Hydra.Evaluator.ManagedIets.JoinReceipt.Claim, Hydra.Evaluator.ManagedIets.JoinReceipt.Claim.confirmed_read, Hydra.Evaluator.ManagedIets.ExitClaim.ArchiveObserved, Hydra.Evaluator.ManagedIets.ExitClaim.archived")
A protected managed capture can archive the manager’s join in its private directory. The capture owner checks the command exit receipt and waits for a successful manager reply. The archive carries the journal identity, attempt, complete source, provider, unit, report count and exit code. Its reader validates the unit before deriving the file name and compares the exact canonical bytes.

The file preserves the same manager observation as the joined journal marker. A caller qualifies retirement by reading the attributed terminal and confirming the matching archive in the trusted capture directory. A capture can write the archive before the journal seals. A missing or interrupted archive leaves that extra evidence unavailable and preserves the logical terminal behavior. The execution boundary still supplies the guarantee that the manager covered every descendant.

`ManagedEvalJobs.lean` runs the actual command helper under a fixture manager. A missing manager success or an unprotected capture leaves no qualifying archive. The fixture changes identity, attempt, source, provider, unit, count and exit code independently. A truncated or missing file is unconfirmed, and a failed exclusive write preserves the journal’s command result and join marker.
:::

:::theorem "managed-evaluator-retirement" (parent := "evaluation-admission-implementation") (uses := "managed-command-settlement, evaluation-replacement-grant, prelaunch-dispatch, evaluation-prelaunch-race") (lean := "Hydra.Controller.RemoteEvaluationWork.NamedCapacity.retirement, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.PairedRetirement, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.retired, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Sent.pending")
After protected Start, recheck the exact grant. An open attempt stops settlement at the read, even with fencing enabled. A missing attempt or reserved cancellation marker can lead to retirement. Pair the protected receipt with the actual exchange in one history.

If this path returns a settlement, it observed a later assignment and a different operation while checking the original hold. It checked that the successor uses another authority or attempt. It received a new or replayed exclusion, reread a matching zero-report cancellation without a join, received stale resolution and called release on the original assignment. The release result can be false. Every history preserving the exchange’s winner denies fresh begin even to a delayed request with a changed binding.

In `ManagedEvalJobs.lean` a missing manager leaves a pending capture handoff. A replacement holds a second slot. An attempt to reserve a third is refused without a receipt. Retirement first makes the delayed owner return existing after reopen and a changed token conflict. Only the replacement stays charged. In the opposite order the owner consumes begin before the command submission fails. The journal stays open, retirement sees an occupied attempt and both charges remain.
:::

:::theorem "managed-replacement-settlement" (parent := "evaluation-admission-implementation") (uses := "managed-start-lost-reply, managed-command-settlement, managed-evaluator-retirement, named-capacity-headroom") (lean := "Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Grpc.Slot, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Grpc.scope, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Grpc.units, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Grpc.Fresh, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Grpc.Overlap, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Grpc.Overlap.charged, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Grpc.ReflectsRelease, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Grpc.Overlap.released, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Grpc.Disposition, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Grpc.Settled, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Grpc.unused, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Grpc.completed, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Grpc.installed")
For one replacement plan, the fresh comparison adds the canonical demand while the original assignment remains charged. Both attempts fit every named limit. After a hidden creation and listener replacement, retrying the new dispatch observes the retained producer and returns existing. The invocation stays fixed while the attempt advances and its operation changes.

The earlier dispatch settles on its original handle. A protected unused permission needs a new or replayed exclusion, a zero-report cancellation and continued denial of begin. A managed command in the ordinary Iets profile needs a joined terminal and independent manager evidence for the descriptor, report count, outcome and unit. Either derivation of settlement checks stale resolution and a successful release. The next held-set read retains the replacement and every unrelated hold. Each resource returns to its load before replacement.

Supply the physical ordering of these calls, handler pairings, one protected journal and ledger through reopen, accurate owner and grant observations, and the manager's coverage of all consuming work. The ledger projections require a fresh comparison checked against headroom, stable holds up to release and an exact release step followed by the read. Matching pins alone cannot establish continuity. Other interleavings remain open.

In `ManagedEvalJobs.lean` a managed callback consumes the successor's journal permission without starting a command. The fixture withholds that reply, reopens both stores and observes replay through a fresh listener with the detached owner. It reopens the ledger again after the predecessor's protected retirement or joined completion. Open and unjoined controls retain both holds.
:::

:::theorem "joined-evaluation-retry-inspection" (parent := "evaluation-admission-implementation") (uses := "headless-named-evaluation-consumer, joined-attempt-resolution, exit-diagnostic-policy") (lean := "Hydra.Controller.NamedEvaluationConsumer.JoinedRetry.inspect, Hydra.Controller.NamedEvaluationConsumer.JoinedRetry.independent_of_writers, Hydra.Controller.NamedEvaluationConsumer.JoinedRetry.proposed, Hydra.Controller.NamedEvaluationConsumer.JoinedRetry.grants_successor")
Inspect one explicit retry against a protected journal and ledger. Replacing the reservation writers leaves inspection unchanged. Assume observational read and quiescence callbacks. A recorded successor receipt reports history only. A fresh proposal requires the exact predecessor receipt, no observed successor receipt, the pending predecessor stamp, a sealed command failure with a join, authorization to abstain and retry, confirmed whole-attempt quiescence and an unknown journal observation for a higher attempt. The observation cannot establish exclusive ownership.

In `JoinedEvaluationRetry.lean` the same diagnostic fails inspection without authorization. Releasing the old charge leaves the stamp pending and inspection can still propose. These separate reads confer no permission at effect time.

For matching histories and authenticated quiescence of a still-held attempt, suppose the request policy abstains on that seal. With the same pending winner, fresh operation and admissible placement after retirement, the {bpref "joined-attempt-resolution"}[abstract successor step] agrees with its grant receipt. The {bpref "managed-evaluator-execution-boundary"}[deployed boundary] remains open. Inspection leaves one-shot settlement unchanged and executes no release, grant or Start.
:::

:::theorem "joined-evaluation-retry-command" (parent := "evaluation-admission-implementation") (uses := "joined-evaluation-retry-inspection, evaluation-replacement-command, held-grant-rounds") (lean := "Hydra.Controller.NamedEvaluationConsumer.retryFile, Hydra.Completion.ResourceReservedSQLite.turnoverWhen, Hydra.Controller.NamedEvaluationConsumer.JoinedRetry.run, Hydra.Controller.NamedEvaluationConsumer.JoinedRetry.transferred, Hydra.Controller.NamedEvaluationConsumer.JoinedRetry.replay")
A fresh transfer result requires the {bpref "joined-evaluation-retry-inspection"}[authorized proposal] followed by a positive provider comparison on the same key, predecessor stamp and new operation. If confirmation recovers the exact predecessor and lookup returns the expected successor receipt for the prepared call, replay reports its assignment without a second transfer.

The SQLite command checks the linked headless queue and excludes retained browser selections. At one pinned writer transaction it checks the pending winner, old receipt, hold, charges and unused operation. It transfers the same demand to the next assignment. Concurrent settlement can prevent the comparison. A duplicate can lose the race and need another receipt lookup.

In `JoinedEvaluationRetry.lean` two scheduler processes use a protected evaluator reader. The first reply is discarded. The second recovers the grant. A reopened held sweep then reaches a scripted Start and later settles the successor. Separate controls cover stale settlement, competing replacement, an independently released stamp and rollback after suppressed charge insertion.

The Lean result concerns the provider calls. The SQL transaction is tested. Protect the registration, permission, exclusive identities and histories through the comparison. The fixture supplies joined terminals. Physical containment and truthful quiescence remain part of the {bpref "managed-evaluator-execution-boundary"}[open deployment obligation].
:::

:::theorem "joined-evaluation-retry-owners" (parent := "evaluation-admission-implementation") (uses := "joined-evaluation-retry-command") (lean := "Hydra.Controller.NamedEvaluationConsumer.JoinedRetry.collision, Hydra.Controller.NamedEvaluationConsumer.JoinedRetry.available, Hydra.Controller.NamedEvaluationConsumer.JoinedRetry.available_iff, Hydra.Controller.NamedEvaluationConsumer.JoinedRetry.Guarded, Hydra.Controller.NamedEvaluationConsumer.JoinedRetry.transferred_excludes")
Assume a guarded provider and a complete inventory of decoded evaluator reservations at its comparison. A fresh transfer excludes every listed owner of the same request generation and grant operation. Within the same protected journal it also excludes reuse of either the invocation and attempt pair or the producer token.

The SQLite command applies the same combination of comparisons under the writer lock. It reads all successful grants, including released ones, and all pending proposals on the ledger. Even an opaque proposal blocks its own key and operation. The proof assumes the provider implements the guard. The tests cover the SQL projections of canonical descriptors.

In `JoinedEvaluationRetry.lean` an unknown journal target passes inspection while another claimant already holds its number. The transaction refuses before and after that claimant releases the charge. A pending proposal in another scope also blocks transfer. A different journal can use the same numbers and token.

Other ledgers, unsubmitted permissions and later writers that bypass this check still need exclusive allocation. Invocation ranges alone do not assign successor attempts.
:::

:::theorem "postgres-evaluation-turnover" (parent := "evaluation-admission-implementation") (uses := "joined-evaluation-retry-command, joined-evaluation-retry-owners, retained-evaluator-failure-policy, authority-call-retry, scheduled-report-reader") (lean := "Hydra.Controller.NamedEvaluationConsumer.JoinedRetry.Eligibility.verified, Hydra.Completion.ResourceReservedPostgres.provisionTurnoverReceipts, Hydra.Completion.ResourceReservedPostgres.turnoverWhen, Hydra.Completion.ResourceReservedPostgres.readTurnoverReceipt, Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.predecessor, Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.retained_policy, Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.cite, Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.run, Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.transferred, Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.Provenance, Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.recovered, Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.recorded")
A retry requires an authenticated joined failure and authority for this instruction. The original registration must explicitly permit an independent successor, declare an empty materialization selection and retain the abstention rule. Check the absence of registered children independently. The rule applies to either a retained placement template or explicit offers. The original binding carries the permission and selections through enrollment and replay. The fresh result uses the attributed inspection to encode the original enrollment, report count, producer attempt, source, joined unit and command outcome.

The PostgreSQL transaction compares the pending winner, both call identities and the complete charged vector. It changes the winner, moves that vector to the successor and inserts its paired citation in the same transaction. An incomplete update rolls back. Reread the complete inventory of successful grants and pending proposals under locks. A new preparation need not acquire the pool lock, so the comparison locks the proposal table. A changed inventory can defer a retry even when the new row belongs to unrelated work.

A historical retry reads both immutable grant calls and stamps linked by the paired citation. It checks the original enrollment and decodes the joined failure for the same attempt and source. It can recover after successor release without consulting current quiescence. The {bpref "authority-call-retry"}[authority retry protocol] describes replay of the retained call across a lost response. Here the native fixture exercises that cut at the database boundary. Provision the append-only receipt table explicitly. Prior grants earn no receipt during provisioning. An older registration without the explicit permission can retain a historical citation while remaining ineligible for this visitor. A missing pair cannot justify a historical turnover. The evidence assumes an authentic ledger in which the paired record came from the guarded writer. A privileged writer can bypass the receipt table’s mutation guard. A forged canonical join for the same occurrence would need an independent original citation to detect.

`PostgresEvaluationTurnover.lean` exercises saturated vector preservation, rollback on suppressed slot or receipt writes, competing proposals, restart with hidden replies and refusal of crossed or missing evidence. It compares identical grant and charge rows after atomic transfer and after an ordinary grant with spare capacity followed by release. Only atomic transfer has the citation. Both placement forms transfer when the exact same retry prerequisites hold. Omission, malformed or unsupported permission and nonempty selections refuse while leaving the predecessor charged. The fixture supplies a synthetic joined journal record.

Authenticate physical quiescence and retry permission independently. Keep source and child histories stable through comparison and include all authorized writers in the inventory. Use READ COMMITTED transactions on the pinned writer with permission to lock the proposal table. The {bpref "postgres-evaluation-turnover-successor"}[explicit successor visitor] is separate from the installed first-grant visitor. The installed SQLite retry command still serves its existing headless scope.
:::

:::theorem "evaluation-retry-receipt-recovery" (parent := "evaluation-admission-implementation") (uses := "retained-evaluator-failure-policy, postgres-evaluation-turnover") (lean := "Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.cited_recovers, Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.transferred_recovers")
A confirmed PostgreSQL retry uses the original registration's abstention and retry permission. Before transferring the hold, the writer asks the cold reader to reconstruct the proposed successor and joined failure. Replacement connections with the same configuration and intent must accept the same enrollment and read the writer's bytes from the paired grant receipts. Under these conditions recovery returns the exact proposed call and inspected report, including assignment, descriptor, report count, unit, exit code and diagnostic. The citation result also applies after a lost reply given independent evidence that the transaction stored those bytes for that proposal.

The citation alone does not identify the successor. Protect the transaction and both histories, authenticate the original report and retry instruction, and confirm whole-attempt quiescence separately. A unit name alone cannot establish source attribution. Recovery supplies historical evidence and grants no permission to launch.

In `PostgresEvaluationTurnover.lean` a custom decoder reports a command failure with exit code zero. Even with an approving instruction the reader rejects it before turnover, leaving the original hold and no successor receipt. The ordinary decoder then reports exit code seven. After a lost transfer reply and PostgreSQL restart, recovery returns the exact original failure and successor with the evaluator journal unavailable.
:::

:::theorem "postgres-evaluation-turnover-successor" (parent := "evaluation-admission-implementation") (uses := "postgres-evaluation-turnover, retained-evaluator-failure-policy, held-grant-rounds, authority-call-retry") (lean := "Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.Successor.select, Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.Successor.selected, Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.Successor.visit, Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.Successor.visited, Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.Successor.no_transfer, Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.Successor.not_current, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.begin")
An explicit visitor takes the retained retry intent and one held row. It reopens the original enrollment and exact pair, checks that the row carries the successor call and stamp, then chooses the protected route for the same journal and claimant. A missing pair or different current dispatch ends the visit before producer operations. The visitor uses the original abstention rule on the exact successor’s command failure.

The common consumer independently checks the current dispatch before Start. A release after the last successful check can still precede the Start callback. An ordinary local journal can then admit the request. A deployed execution boundary must fence that late revocation and enforce durable begin. A completed visit can observe an existing begin, a terminal or a newer dispatch. A fresh launch requires evidence from the execution boundary.

After restarting PostgreSQL, `PostgresEvaluationTurnover.lean` reads the successor from the held cursor. Missing provenance, a different claimant, a different authority, a crossed token and a discrepant assignment refuse the visit. A protected SQLite fixture callback admits once and returns existing on replay. A joined successor failure leaves the request pending under the original abstention rule. After explicit release, receipt recovery still works and the retained held row cannot reenter the consumer.

The visitor handles one explicit successor. The first-grant visitor still checks assignment zero. Automatic discovery, deployed retry commands and further successors require additional enrollment and policy evidence.
:::

:::theorem "postgres-evaluation-successor-retirement" (parent := "evaluation-admission-implementation") (uses := "postgres-evaluation-turnover-successor, evaluation-prelaunch-race, managed-evaluator-retirement, execution-settlement-history") (lean := "Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.Successor.Retirement.request, Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.Successor.Retirement.confirm, Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.Successor.Retirement.confirmed, Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.Successor.Retirement.occupied_requires_join, Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.Successor.Retirement.cancel, Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.Successor.Retirement.retired")
An operator can cancel one exact successor. Recover the paired turnover, select the original protected journal and prove retirement for the granted attempt and source. A successful prelaunch fence and its exact zero-report readback exclude a new producer in any preserved history. If Begin won, require an attributed command terminal with a joined occurrence and verify whole-attempt quiescence before trying cancellation.

Release requires a committed or replayed cancellation for the same claimant and assignment. A losing cancellation leaves the lawful competing outcome and its hold for ordinary settlement. A lost cancellation reply can leave a terminal request charged until the exact caller retries. Distinguish the trusted physical observation and reply pairing from the database’s retained decision.

`PostgresEvaluationTurnover.lean` pauses the visitor after the last positive dispatch read. A protected SQLite fence wins before release and the delayed Begin returns existing. Losing the fence reply holds capacity until exact replay. When Begin wins, an open journal, a joined marker without independent confirmation and confirmation for another unit each retain the charge. The fixture also hides the cancellation reply and races a lawful successful outcome in PostgreSQL.

This is an explicit cancellation adapter. Its release proof covers calls through that adapter under authenticated roles and preserved histories. Low-level ledger access and the common terminal settlement path have their own authorization requirements. The installed evaluator routes still need the same physical-boundary and writer protection before rollout.
:::

:::definition "postgres-evaluator-retry-command" (parent := "evaluation-admission-implementation") (uses := "postgres-evaluation-turnover, postgres-evaluation-turnover-successor, postgres-evaluation-successor-retirement, managed-evaluator-join-archive") (lean := "Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.dedicated, Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.run, Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.recorded, Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.Successor.visit, Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.Successor.Retirement.cancel")
The evaluator reconciler offers three explicit operator commands. Run them with `nix run .#hydra-evaluation-reconciler-postgres --` followed by one option, a deployment file and a request file.

- `--retry-evaluation` checks the failed predecessor and transfers its charge. An exact retry reports the retained pair.
- `--visit-retry-successor` advances the selected live successor. A completed visit can leave evaluation pending.
- `--cancel-retry-successor` confirms an unused fence or joined producer, cancels the exact assignment and attempts release.

The deployment file pins the registry, ordinary ledger, scope, protected evaluator and local join directory. The request names its action, exact original grant, successor identities and expected joined failure. Fresh joined evidence requires the archive from that evaluator’s capture directory. Historical turnover reads the retained pair and checks the same failure across restarts. Unused cancellation uses the protected journal fence.

All three commands accept an optional top-level `reportReconstructionBytes` in the deployment file (default 16 MiB). A protected seal check can read the first report as well as the terminal. Size the reader for both and retry a short read with the same request. Covering every admitted record remains a {bpref "grpc-evaluation-large-record-transport"}[transport obligation].

Provision the dedicated ledger and enrollment before issuing a command. A legacy held observer disqualifies the ledger. This deployment relies on exclusive trusted writer roles and a cohosted archive reader. The scheduled transfer and roster commands retain their existing deployment configuration and entry points.

The CLI fixture drives a real protected gRPC evaluator and managed capture under a controlled manager. A changed pin, missing archive or legacy held observer refuses before transfer. Offline replay recovers the saved pair. For a failed predecessor with a first report over 4 MiB, a budget one byte short preserves the original charge and archive and leaves the successor journal empty. The exact budget transfers the charge without rerunning the producer. The fixture exercises both cancellation cases. An unused fence prevents Start, and a started successor retains its charge until the exact joined archive is restored.

The {ref "managed-iets-retry-check"}[stock Iets Linux guest] exercises cancellation while a detached process remains in the command cgroup and again after exit with the archive withheld. It leaves {bpref "managed-evaluator-execution-boundary"}[manager replacement and continuity] open.
:::

:::theorem "managed-evaluator-execution-boundary" (parent := "evaluation-admission-implementation") (uses := "managed-evaluator-completion-receipt, managed-evaluator-retirement, managed-replacement-settlement, worker-replacement-settlement") (tags := "open-obligation")
*Open obligation.* Establish continuity of the reservation, protected journal and manager through failure and replacement. Relate each actual grant and handoff to one launch permission, including unused permissions and concurrent Starts. Preserve the winning retirement or the whole-boundary completion evidence and bind it to the exact journal terminal. Verify that settlement removes only the original charge and that overlapping attempts retain both charges within capacity.
:::

:::theorem "detached-owner-competition" (parent := "evaluation-admission-implementation") (uses := "detached-owner-begin, managed-evaluator-retirement, managed-replacement-settlement") (lean := "Hydra.Evaluator.ManagedIets.Detached.Authority.ReplyAt, Hydra.Evaluator.ManagedIets.Detached.Authority.after_binding, Hydra.Evaluator.ManagedIets.Detached.Authority.two_owners")
Assume two supplied files for one exact request and two returned owner calls. Order their protected SQLite write transactions at distinct positions in one preserved history of begin and prelaunch requests for this attempt. Assume each transaction answers according to the preceding prefix. At least one owner returns with the IO state of acknowledgement and cleanup alone after begin. A matching first binding makes every later owner report existing, including after retirement. A different first binding yields conflict. A receipt alone cannot recover the order.

In `ManagedEvalJobs.lean`, successive native listeners submit the same grant before either owner runs. A synthetic manager queues both files. Deliver the second first and replay the first while the evaluator is live. Count one evaluator child. The old charge survives child exit and a withheld manager response. Even after the seal, denying quiescence retains both charges. Accepting the joined command releases only the old charge. Retiring first instead leaves zero children and both owners replay.

The `managed-iets-evaluator` VM passed on `x86_64-linux` at `79bffd7f` with one host and continuous SQLite journal and reservation histories. After the launcher, Iets and the command helper exited, one descendant remained in the {bpref "managed-local-evaluator-join"}[systemd command cgroup] with all three standard streams on `/dev/null`. Listener replacement and trigger replay preserved the capture owner, systemd invocation and original charge. The attempt stayed open and the second job waited. After the descendant exited, the VM observed an empty or removed cgroup, a joined failure matching the original unit, attempt and source, release of that exact grant and completion of the waiting job.

The {bpref "managed-evaluator-execution-boundary"}[deployment obligation] still requires authenticated handoff, preserved commits and manager coverage of every descendant. Restoring an earlier database copy with the same identity can admit another begin. A manager that waits only for the direct child can report success while a descendant remains live.
:::

:::theorem "detached-owner-seal" (parent := "evaluation-admission-implementation") (uses := "detached-owner-competition, detached-owner-begin, managed-evaluation-marker-binding") (lean := "Hydra.Evaluator.ManagedIets.Detached.Acknowledged, Hydra.Evaluator.ManagedIets.Detached.Authority.seal_acknowledged, Hydra.Evaluator.ManagedIets.Detached.Authority.sealed_competitor")
When a detached owner returns a sealed result for a protected handoff, the same journal handle acknowledged creation under the attributed source and accepted the terminal write for that attempt and report count. The write carries the logical outcome alone or a joined encoding for that attempt and source. Either a fresh seal or a replay can supply the acknowledgement.

Place that owner's begin and a rival's begin at distinct positions in one preserved transaction history for the attempt. Assume both replies follow their preceding prefixes. The sealed owner came first. If the two valid operation tokens differ, the rival returns conflict and stops after acknowledgement and cleanup, even if its request arrived first.

A SQLite counterexample swaps in a copy made before begin while the producer runs. The copy has the same journal ID and attempt, another source and an identical zero-report exit 23 marker without a join. The original handle replays that seal through the admission check and capture returns sealed. The original database still has no terminal. Preserve the commits through the reader's observation and establish manager coverage separately before releasing a charge.
:::

:::definition "shared-shard-evaluator-admission" (parent := "evaluation-admission-implementation") (uses := "shared-gateway-evaluation, web-shard-orchestration") (lean := "Hydra.Web.Jobsets.Sharded.coordinate, Hydra.Web.Jobsets.EvaluationAdmission.Pool.producer, Hydra.Web.Jobsets.EvaluationAdmission.Producer.openJournal")
Each fixed child has a separate grant keyed by invocation and attempt. Saved placement checks producer authority, token and compiled profile. Capacity refusal leaves the child pending. Exact execution evidence permits individual settlement before partition completion. Successors can replay exact sealed children without Start, before or after physical release. Parent closure still requires settlement and coverage.
:::

## Publishing an evaluator's derivations

:::definition "producer-derivation-publication" (parent := "journal-evaluator-implementation") (uses := "detached-managed-evaluator-capture, iets-derivation-correspondence, nix-derivation-handoff, nix-publication-capture") (lean := "Hydra.Evaluator.DerivationPublication.Config.validate, Hydra.Evaluator.DerivationPublication.onAppend, Hydra.Evaluator.DerivationPublication.publish, Hydra.Evaluator.DerivationPublication.Result")
Managed SQLite opt-in permits one export per confirmed append or exact replay of a selected job. Check requested outputs against the derivation, copy its closure to the file cache via Nix, verify recursively and compare metadata. Require configured signer name on every entry. Operator controls cache, key and origin.

Publication between records shares a Nix polling budget and may delay discovery. Failure preserves the report and permits continuation. Lost append replies can skip export. No default restart scan. Retention remains external. Workers independently verify route visibility before launch. See the {ref "scheduled-web-checks"}[two-host test].
:::

:::theorem "producer-publication-before-append" (parent := "journal-evaluator-implementation") (uses := "producer-derivation-publication, postgres-protected-evaluation-journal") (lean := "Hydra.Evaluator.DerivationPublication.beforeAppend, Hydra.Evaluator.ManagedIets.Detached.beforeAppend_selected")
For a report that decodes to a positive at a selected name, any returned verdict from the wrapped append follows verified publication of that report. The underlying journal receives the same attempt, ordinal and bytes and returns that verdict.
:::

:::proof "producer-publication-before-append"
Unfold the wrapper. Admission failure gives no verdict. Decode the stated positive and split the sequence of IO actions at publication. Only verified publication reaches the underlying append. Even a rejected append may therefore leave a signed copy.

`DerivationPublication.lean` records the bytes then throws to model a lost reply. Publication after confirmation misses the copy. With the wrapper, a fresh Nix store imports and verifies the derivation closure after the origin moves offline. A separate conflict leaves the copy intact. A missing key prevents the first append and seal.

The protected PostgreSQL owner opts in per managed profile. `ManagedPostgresEvaluator.lean` uses a simulated manager and producer with a real journal. Failed export leaves an open Begin with no reports. Exact Start replay launches nothing. The ordering theorem applies only to calls through the wrapper. Older rows and direct writers need separate evidence. Independent storage, retention, key custody and receiver verification remain {ref "producer-cache-deployment"}[deployment obligations].

The {ref "managed-iets-postgres-loss-check"}[evaluator host-loss fixture] recovered the open prefix and signed derivation closure with PostgreSQL and the cache on separate surviving storage. It preserved the same authority, source, report and open attempt across the cut.
:::

:::definition "journal-authority-binding" (parent := "journal-evaluator-implementation") (uses := "durable-evaluation-operation-attribution") (lean := "Hydra.Evaluator.JournalAuthority.Id, Hydra.Evaluator.JournalAuthority.SQLite.provision, Hydra.Evaluator.JournalAuthority.SQLite.openDatabase, Hydra.Evaluator.JournalAuthority.SQLite.transaction")
Provision new SQLite journals once with a fresh random identifier returned to the operator. Require it on protected reopen and inside each transaction, including detached writes. Missing files cannot silently recreate that history.

Copies inherit identity. Preserve commits, exclude writable forks and retire unaware processes. Read-only repair may require service recovery of interrupted writes.
:::

:::definition "producer-publication-repair" (parent := "journal-evaluator-implementation") (uses := "producer-derivation-publication, journal-authority-binding") (lean := "Hydra.Evaluator.DerivationPublication.Repair.Citation.decode, Hydra.Evaluator.DerivationPublication.Repair.Valid.authority_unique, Hydra.Evaluator.DerivationPublication.Repair.read, Hydra.Evaluator.DerivationPublication.Repair.run")
`--repair-publication` shares a typed journal identity between reader and citation. Valid citation fields determine at most one identity. Resolve original managed executable including `nixEvalJobs`. Check source, attempt, operation and ordinal against the committed positive, then selected name, output and derivation against declarations before configured republication.

Repair can run on open evaluations without relaunch or journal advance. It establishes neither controller selection nor future availability. The {bpref "producer-publication-sweep"}[startup scan] derives citations automatically.
:::

:::definition "producer-publication-sweep" (parent := "journal-evaluator-implementation") (uses := "producer-publication-repair, journal-authority-binding") (lean := "Hydra.Evaluator.DerivationPublication.Repair.SQLite.sweep, Hydra.Evaluator.DerivationPublication.Repair.republish")
`repairPublicationOnStartup` requires provisioned `prelaunchAuthority` and managed `derivationPublication`. Each validated serve invocation starts one background SQLite pass before listener bind, even if bind fails. Current export policy covers matching historical reports including prior exports. Preserve original profile, executable and store mapping.

Scan ≤64 coordinates per batch through initial maximum row ID. Require append-only history without `VACUUM`. IDs only bound scanning. Reconstruct matching positive citations and reread through the protected reader before retry without journal mutation. Export failure permits continuation. Inventory failure stops scanning. Later appends and missed exports may need restart or explicit repair. Delivery remains open.
:::

## Realization registration from reports

:::definition "realization-registration-recovery" (parent := "recoverable-dispatch-implementation") (uses := "realization-citation-from-membership") (lean := "Hydra.Controller.RealizationHandoff.recover")
Sweep committed citations through a capability preserving exact retry keys across authority changes. Scope read failure stops the sweep. Uncertain replies permit per-citation retry from durable evidence. Current demand and assignment govern dispatch.
:::

:::definition "sql-realization-registry" (parent := "recoverable-dispatch-implementation") (uses := "selection-registration-interface, realization-registration-replay") (lean := "Hydra.Controller.SQLiteRealizationRegistration.openRegistration, Hydra.Controller.PostgresRealizationRegistration.openRegistration")
Each adapter owns an exclusive request-ID interval respected by all completion writers. Transactions compare exact origin and evidence to recover or allocate keys. Conflicts and exhaustion preserve prior bindings. Inventory includes ungranted registrations. PostgreSQL successors must preserve the acknowledged prefix.
:::

### Selecting and checkpointing named reports

:::theorem "named-report-selection-coverage" (parent := "evaluation-admission-implementation") (uses := "report-registration-checkpoint, accepted-report-prefix") (lean := "Hydra.Controller.NamedEvaluationMaterialization.mem_selectedOutputs_iff, Hydra.Controller.NamedEvaluationMaterialization.First, Hydra.Controller.NamedEvaluationMaterialization.Required, Hydra.Controller.NamedEvaluationMaterialization.pageIntents, Hydra.Controller.NamedEvaluationMaterialization.mem_pageIntents_iff, Hydra.Controller.NamedEvaluationMaterialization.configure, Hydra.Controller.NamedEvaluationMaterialization.selected_iff_required, Hydra.Controller.NamedEvaluationMaterialization.checkpoint_required_recoverable, Hydra.Controller.NamedEvaluationMaterialization.Required.same_ordinal, Hydra.Controller.NamedEvaluationMaterialization.no_empty_checkpoint_of_required")
For fixed prefix, producer rules and evidence, batch membership equals required page intents. Each cites the first new name occurrence, a positive with configured output even if path unknown. All selected outputs for one name share the ordinal. With any requirement, clearing intents cannot authorize checkpoint against an empty secured set.

In a working state reachable from ready, the checkpoint guard requires a binding or retained reconstruction evidence for every intent. The model compares exact answers. Prior prefix validity and runtime treatment of reordered output maps remain open.
:::

:::theorem "selection-from-open-prefix" (parent := "evaluation-admission-implementation") (uses := "named-report-selection-coverage") (lean := "Hydra.Controller.ReportMaterialization.Core.selectRow, Hydra.Controller.ReportMaterialization.Core.AcceptedReport.intent, Hydra.Controller.NamedEvaluationMaterialization.OpenPrefix.Offers, Hydra.Controller.NamedEvaluationMaterialization.OpenPrefix.offers_iff, Hydra.Controller.NamedEvaluationMaterialization.OpenPrefix.after_prefix, Hydra.Controller.NamedEvaluationMaterialization.OpenPrefix.offers_after_prefix_iff, Hydra.Controller.NamedEvaluationMaterialization.OpenPrefix.offered_iff_required, Hydra.Controller.NamedEvaluationMaterialization.OpenPrefix.repeat_positive")
Successful classification of framed rows under producer rules preserves open-table input and all earlier names including diagnostics. Offer exactly on first binding to a job containing a requested output, even with unknown path. Cite ordinal, attempt, segments and output. Evidence uses original input and job.

No seal or successful suffix required. Equal job observations preserve the first positive. Differences conflict. Successful page classification matches required membership. Order, multiplicity, input attribution and registration success remain separate.
:::

:::theorem "named-first-report-receipt" (parent := "evaluation-admission-implementation") (uses := "named-report-visit, runtime-page-delivery") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Visit.Observed.first_page, Hydra.Controller.NamedEvaluationMaterialization.Visit.Observed.first_receipt")
Suppose the selected consumer returns normally after polling a nonempty page from ordinal zero. Assume neither the journal position nor the page carries a terminal marker. The page matches the reader’s reply and the session permits another pull. No prior row has an ordinal below zero, so the prior lookup must be empty. The registry returns a receipt for every selection due from the page before the consumer appends its rows.

If the first row reports a job, the registry returns a key under the parent request and generation for each configured output the job declares, even with an unresolved path. A replay can return an existing key. The receipt says nothing about whether the producer is still running or a worker has started.
:::

:::theorem "named-replayed-start-delivery" (parent := "evaluation-admission-implementation") (uses := "managed-start-grpc-pairing, managed-start-lost-reply, named-report-visit, runtime-page-delivery, named-sqlite-replay") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Visit.replayed_visit, Hydra.Controller.NamedEvaluationMaterialization.Visit.Confirmed.discovered")
Assume a managed handler’s successful entry survives for the exact descriptor. The {bpref "managed-start-lost-reply"}[lost response] case supplies this handler observation when paired with the original call. Pair a successful protected Begin with the current managed handler. Require agreement on the original grant assignment, resolution to the same protected route, a matching selection and a normally returned visit. Continued authority at poll time requires its own evidence.

Begin reports an existing attempt. The visit checks enrollment and confirms the same grant and assignment. Its poll may find the attempt unknown. A returned page matches the requested ordinal, attempt and attributed binding of both handler entries. An empty unmarked page leaves the visit idle.

On append, registration replies cover the selections due from the restored names and the page. A job first seen later in the page qualifies if its name occurs in neither the prior lookup nor earlier rows. Each selected declared output then has a registry receipt under the parent request and generation with the report’s ordinal, including on pages without a terminal marker. The proof relates separate observations. Physical call correlation, journal continuity and physical launch remain open.
:::

:::theorem "named-sqlite-replay" (parent := "evaluation-admission-implementation") (uses := "named-report-visit") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Visit.Opened, Hydra.Controller.NamedEvaluationMaterialization.Visit.priorQuery, Hydra.Controller.NamedEvaluationMaterialization.Visit.Cell, Hydra.Controller.NamedEvaluationMaterialization.Visit.Opened.prior, Hydra.Controller.NamedEvaluationMaterialization.Visit.Lookup, Hydra.Controller.NamedEvaluationMaterialization.Visit.Lookup.agrees, Hydra.Controller.NamedEvaluationMaterialization.Visit.Appended.replayed, Hydra.Controller.NamedEvaluationMaterialization.Visit.Replay, Hydra.Controller.NamedEvaluationMaterialization.Visit.Opened.consecutive, Hydra.Controller.NamedEvaluationMaterialization.Visit.Replay.ordinals, Hydra.Controller.NamedEvaluationMaterialization.Visit.Replay.receipt, Hydra.Controller.NamedEvaluationMaterialization.Visit.omitted")
SQLite requests each fresh name’s first answer. Assume nonblank cells decode to exactly those matches in the replayed prefix plus possible concurrent appends. Parsing restores the answers. The ordinal guard excludes extensions on success, so restored membership and ordered registrations agree with prefix replay for this page.

Chain returned appends from zero for fixed grant, descriptor, policy and registry, carrying frontier and marker forward. Rows cover each earlier ordinal exactly once. Every request due in one pass has a positive response. Dropping a selected first answer makes its duplicate at ordinal one require registration again.
:::

Establish participating visits, producer history, pinned policy and SQL response contract separately. Requested names cannot expose loss of unrelated reports or prior registrations. A commit hidden by error needs independent storage evidence.

:::theorem "named-report-interruption" (parent := "evaluation-admission-implementation") (uses := "named-report-visit, report-registration-lost-reply") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Visit.Interrupted, Hydra.Controller.NamedEvaluationMaterialization.Visit.Interrupted.requests, Hydra.Controller.NamedEvaluationMaterialization.Visit.Failed, Hydra.Controller.NamedEvaluationMaterialization.Visit.Interrupted.aborts, Hydra.Controller.NamedEvaluationMaterialization.Visit.Interrupted.retry")
For a non-inventory profile, after the enrollment, grant, page and prior-row checks pass, a registration I/O error stops this visit before append. Earlier requests have positive replies in order. Either placement evidence failed locally or the parent registry call raised an error.

Retry under the same grant, work descriptor, rules and limits. Keep the fresh rows through the interruption and prior membership for names that can contribute requests there. A successful append then proves both passes called the registry with the same parent intent after the same preceding requests. No seal or common suffix is needed.
:::

An invalid output path can fail before the registry sees that selection. A lost reply can hide a committed key. Key continuity requires a surviving registry history.

:::theorem "named-report-hidden-key" (parent := "evaluation-admission-implementation") (uses := "named-report-interruption, named-sqlite-replay, ordered-runtime-hidden-receipt, named-replayed-start-delivery") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Visit.Interrupted.recovered")
Fix the grant, work descriptor, policy and limits. Assume both SQLite prior queries recover the same replayed prefix at the interrupted row, allowing concurrent appends as specified. The retry matches the fresh rows through that row and can return an append with a different suffix.

Require successful registry replies to preserve bindings in one history across interruption and retry. If that history records the exact interrupted intent with a known key, the retry confirms that key, ordinal and evidence after the same preceding requests. The returned append extends the replay by its actual rows and marker.
:::

:::theorem "named-report-append-retry" (parent := "evaluation-admission-implementation") (uses := "named-report-interruption, named-sqlite-replay, ordered-runtime-retry") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Visit.Registered, Hydra.Controller.NamedEvaluationMaterialization.Visit.Registered.aborts, Hydra.Controller.NamedEvaluationMaterialization.Visit.Registered.retry")
Suppose the selected visit passes its checks and reaches a checkpoint append after the full registration loop returns. An append error ends that visit at the error’s I/O state. The transaction might already have committed.

Consider a retry from the same frontier under the same grant, work, rules and limits. Its page starts with the entire original sequence of rows and can include a further suffix or a newly observed seal. If the retry appends successfully, its parent registration receipts begin with every original intent and key in order, including repeats. The retry extends the replay with its actual rows and marker.

Pair both passes with the actual calls. Establish the producer history and the first answers to both SQLite queries against one replayed prefix. Each positive registry call must retain its exact binding and all earlier bindings. Those bindings must survive from the first append attempt through the retry’s prior read.
:::

The SQLite fixture loses a committed registration reply, recovers the same key and interrupts the checkpoint before submission. A wider retry consumes only the saved row and advances from one to two without a seal. A conflicting answer at ordinal two fails before admission. Restoring that answer lets the sweep reach three with the marker. Losing the next checkpoint reply leaves the durable frontier at four. A hidden commit needs a separate storage observation.

:::theorem "named-report-receipt-origin" (parent := "evaluation-admission-implementation") (uses := "named-report-append-retry, runtime-page-delivery") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Visit.ReceiptOrigin, Hydra.Controller.NamedEvaluationMaterialization.Visit.Registered.origins, Hydra.Controller.NamedEvaluationMaterialization.Visit.ReceiptOrigin.at_poll")
Before checkpoint append, take an indexed intent and key from the successful registration calls. The same index in the selected requests gives the exact parent intent. Its evidence came from the first answer for that name according to the restored names and page prefix, and that answer reported a job. The selected output was configured and declared, even when its path was unknown. The receipt keeps the original report ordinal.

Pair the actual poll with the authenticated producer stream. For each name on the page, the restored names must agree with membership in the protected prefix. The raw record then sits at the cited absolute ordinal and is the first report for its name. No append response or terminal marker is required. A reader can return different records with valid framing and consecutive ordinals. The producer and stream attribution require independent evidence.
:::

### Recovering named reports after competing appends

:::theorem "named-report-history" (parent := "evaluation-admission-implementation") (uses := "named-report-visit, named-sqlite-replay, named-report-interruption, named-report-hidden-key, named-report-append-retry, ordered-runtime-selection") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Visit.submit, Hydra.Controller.NamedEvaluationMaterialization.Visit.Pass, Hydra.Controller.NamedEvaluationMaterialization.Visit.Interrupted.pass, Hydra.Controller.NamedEvaluationMaterialization.Visit.Registered.pass, Hydra.Controller.NamedEvaluationMaterialization.Visit.Linear, Hydra.Controller.NamedEvaluationMaterialization.Visit.Linear.retained, Hydra.Controller.NamedEvaluationMaterialization.Visit.Hidden, Hydra.Controller.NamedEvaluationMaterialization.Visit.Pass.requests, Hydra.Controller.NamedEvaluationMaterialization.Visit.CheckpointWrite, Hydra.Controller.NamedEvaluationMaterialization.Visit.poll_continuity, Hydra.Controller.NamedEvaluationMaterialization.Visit.History, Hydra.Controller.NamedEvaluationMaterialization.Visit.requests, Hydra.Controller.NamedEvaluationMaterialization.Visit.Recovered, Hydra.Controller.NamedEvaluationMaterialization.Visit.History.recovered, Hydra.Controller.NamedEvaluationMaterialization.Visit.Recovered.unique, Hydra.Controller.NamedEvaluationMaterialization.Visit.History.first, Hydra.Controller.NamedEvaluationMaterialization.Visit.History.receipt, Hydra.Controller.NamedEvaluationMaterialization.Visit.History.drained, Hydra.Controller.NamedEvaluationMaterialization.Visit.fork_after_confirmation")
For one reservation history, grant, producer and selection policy, consider finite visits in checkpoint order. Authenticate each page against one producer sequence, including pages that never commit. Supply the SQLite prior cells and the registry transitions for returned and hidden positive calls. Intervening clients may register other requests. The page limit and journal handles may change.

Every committed frontier has consecutive ordinals from zero. Its returned parent requests agree in order and count with one scan. A selected output supplied by the first answer has a receipt before the append. Earlier diagnostics occupy names too. Each positive registration represented by these visits, even one whose reply was lost, retains its original ordinal, evidence and key. Once the consumer has the seal and reaches its count, each such call has a matching returned receipt on a committed page. An early seal alone leaves unread rows possible.

*Counterexample.* Register A at key 8. One branch commits B at 9 and loses the reply. Another commits C at 9 instead. Both retain A and have the same allocation cursor. Retrying B on the second branch allocates 10. On the first, exact replay recovers 9 even at capacity, while renumbering B conflicts.
:::

:::theorem "named-report-readback" (parent := "evaluation-admission-implementation") (uses := "named-report-history") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Visit.positionQuery, Hydra.Controller.NamedEvaluationMaterialization.Visit.PositionCell, Hydra.Controller.NamedEvaluationMaterialization.Visit.Opened.position, Hydra.Controller.NamedEvaluationMaterialization.Visit.frontier, Hydra.Controller.NamedEvaluationMaterialization.Visit.advanced, Hydra.Controller.NamedEvaluationMaterialization.Visit.advanced_frontier, Hydra.Controller.NamedEvaluationMaterialization.Visit.Opened.readback, Hydra.Controller.NamedEvaluationMaterialization.Visit.competing_writer")
Consider an immediate read of the same grant on the same opened SQLite journal after a checkpoint append error. The production visit exits on error. Applying the test on a later sweep requires persistence through the intervening calls. Assume an atomic append, faithful SQL cells and no competing successor before the read. From an unfinished cursor the actual poll must advance the ordinal or introduce a marker on every active page. The decoded position therefore distinguishes rollback from commit even on a marker-only page.

A second writer can install the same successor. The resulting cursor cannot identify which writer succeeded.
:::

:::theorem "named-report-same-checkpoint" (parent := "evaluation-admission-implementation") (uses := "named-report-history, named-report-readback") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Visit.History.same_checkpoint")
For two histories of the same authenticated producer with the same grant and policy, matching next ordinals and marker presence determine the same prefix and terminal observation. If the two registry states extend to a common state by registration operations, the ordered receipts also agree. The contributing writer and page boundaries can differ.
:::

:::theorem "named-report-stop" (parent := "evaluation-admission-implementation") (uses := "ordered-runtime-stop, named-report-history, named-report-visit") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Visit.Rejected, Hydra.Controller.NamedEvaluationMaterialization.Visit.Rejection, Hydra.Controller.NamedEvaluationMaterialization.Visit.Rejected.requests, Hydra.Controller.NamedEvaluationMaterialization.Visit.diagnostic, Hydra.Controller.NamedEvaluationMaterialization.Visit.Rejected.aborts, Hydra.Controller.NamedEvaluationMaterialization.Visit.Rejected.pass, Hydra.Controller.NamedEvaluationMaterialization.Visit.Pass.calls, Hydra.Controller.NamedEvaluationMaterialization.Visit.failed_visit, Hydra.Controller.NamedEvaluationMaterialization.Visit.linear_rounds, Hydra.Controller.NamedEvaluationMaterialization.Visit.Pass.linear")
For a checked enrollment, route and confirmed assignment, take the actual position, active poll and bounded prior answers. A rejection, registration error or append error escapes the visit. The page identifies the producer, source and starting ordinal. Earlier positive calls retain their order. A conflicting report starts no registration for that row. A conflict or exhausted allocator refuses a specific parent request.

The named consumer’s receipt callback returns immediately. Supply the registry transitions for each positive reply and the possible effects of a parent call that raised an error. Only such a call can contribute an unanswered positive registration. Local evidence failure and refusal cannot. An unconfirmed effect can remain unattributed even if the binding exists. A generic visit exception alone does not identify a stopping point.
:::

:::theorem "named-report-range" (parent := "evaluation-admission-implementation") (uses := "named-report-readback, named-report-history") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Visit.Snapshot, Hydra.Controller.NamedEvaluationMaterialization.Visit.Recorded, Hydra.Controller.NamedEvaluationMaterialization.Visit.Opened.recorded, Hydra.Controller.NamedEvaluationMaterialization.Visit.WriteError, Hydra.Controller.NamedEvaluationMaterialization.Visit.Opened.append_error")
On a checkpoint write or validation error the SQLite adapter checks the submitted range and still reports failure. An unavailable check or a negative answer leaves the original error in place. A positive read uses one statement for the grant, policy, completion state and every submitted ordinal, name and encoded report. The decoder checks contiguous ordinals and enough rows at the observed frontier. It preserves the supplied seal, including on a marker-only page.

The position may include a later suffix. Two writers can supply identical rows. Use the actual read result as evidence. An error message alone cannot establish what the database returned.
:::

:::theorem "named-report-concurrent-recovery" (parent := "evaluation-admission-implementation") (uses := "named-report-range, named-report-stop, named-report-same-checkpoint, named-sqlite-replay") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Visit.Forwarded, Hydra.Controller.NamedEvaluationMaterialization.Visit.at_call, Hydra.Controller.NamedEvaluationMaterialization.Visit.Recovery, Hydra.Controller.NamedEvaluationMaterialization.Visit.History.compare, Hydra.Controller.NamedEvaluationMaterialization.Visit.Pass.recovery, Hydra.Controller.NamedEvaluationMaterialization.Visit.Pass.readback")
Fix the grant, work, selection and evidence policy, producer sequence and outcome. Justify the earlier checkpoint and the position returned by readback with contributing visit histories, the failed page by the same stream and its prior query by the SQLite cell contract. Supply a linearization of the attempt’s positive replies and any attributed hidden commit. Require the registry after the attempt and the observed registry to have a common continuation through registration operations.

Start with the earlier checkpoint’s receipts. Append the confirmed pairs from this attempt and any attributed positive registration whose reply was lost. This list is a prefix of the observed receipts exactly when the observed list is long enough. Order, repeated occurrences, citation bytes and keys all agree. A matching range read supplies sufficient coverage even when a different writer splits the page and continues farther.

At a crash inside a parent call, the classifier through the current row, the earlier replies and the selected intent determine the exact request forwarded. Its place in the request order requires neither a reply from that call nor classification of later rows.

*Counterexample.* Register A, then reject a conflicting answer for A. A writer that commits just the first row can recover the receipt despite the conflict. Requiring a successful append of the full page would miss this case.
:::

:::theorem "named-report-ledger" (parent := "evaluation-admission-implementation") (uses := "named-report-concurrent-recovery") (lean := "Hydra.Controller.NamedEvaluationMaterialization.SQLite.Scope, Hydra.Controller.NamedEvaluationMaterialization.Visit.SourceOpened, Hydra.Controller.NamedEvaluationMaterialization.Visit.round_scope, Hydra.Controller.NamedEvaluationMaterialization.Visit.GrantRead, Hydra.Controller.NamedEvaluationMaterialization.Visit.AtCut, Hydra.Controller.NamedEvaluationMaterialization.Visit.History.interrupted_call")
A successful sweep opener supplies the reservation store’s identity to registration verification, journal opening and cursor opening. Both openings use the configured selection bytes. Each contributing visit and the later readback must use that scope.

Suppose a process stopped inside one parent registration. Identify the reached request from the classifier and earlier replies. Authenticate its page and prior cells. Place the registry after those replies and the registry at recovery at any two prefixes of one retained operation sequence. If a reopened reader confirms the attempted range and contributing visits explain the observed frontier, the earlier receipts followed by the interrupted request and its recovered key form a prefix of the checkpoint receipts. A contributing visit obtained a positive reply. Replaying at the observed registry returns that key even at capacity. Any binding for this request anywhere in the sequence agrees.

The proof requires no evidence that the interrupted call committed. A competitor can register the same request and append the page in smaller pieces. Even identical replies and rows cannot identify the writer. The SQLite fixture substitutes a ledger with the same grant, policy and rows but a different identity. Old handles reject the substitution. A writable copy preserving the identity still needs fencing.
:::

### Advancing the named report checkpoint

:::theorem "retained-report-kind" (parent := "evaluation-admission-implementation") (uses := "iets-mixed-profile-admission, evaluation-dispatch-work") (lean := "Hydra.Evaluator.Profiles.ReportKind, Hydra.Controller.RemoteEvaluationWork.Descriptor.classifyReports, Hydra.Controller.RemoteEvaluationWork.Descriptor.created, Hydra.Controller.RemoteEvaluationWork.Descriptor.decoded_reports, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.interpreted_reports, Hydra.Controller.NamedEvaluationMaterialization.Checkpoint.Grant.work, Hydra.Controller.NamedEvaluationMaterialization.Checkpoint.Grant.ordinary")
A successful ordinary checkpoint lookup classifies the original profile bytes in the charged grant as ordinary. Each descriptor decode derives the report kind from those bytes. A partitioned profile fixes its journal before admission. The checkpoint rejects it even at the matching journal.
:::

:::proof "retained-report-kind"
Creation checks the report binding and preserves the input bytes. Recovery repeats creation and compares the canonical encoding with the retained work. The checkpoint uses the resulting classification. There is no independently stored report kind.

`IetsInventoryProfile.lean` replays a legacy grant and checks that an extra classification field is refused. Opaque UTF-8 profiles remain ordinary for admission. A malformed inventory marker fails admission. An unknown managed execution marker on an ordinary profile still fails when settlement checks the terminal evidence.
:::

:::theorem "postgres-named-report-checkpoint" (parent := "evaluation-admission-implementation") (uses := "postgres-named-capacity-ledger, named-report-range, named-report-visit, retained-report-kind") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Checkpoint.Grant, Hydra.Controller.NamedEvaluationMaterialization.Checkpoint.Grant.original, Hydra.Controller.NamedEvaluationMaterialization.Checkpoint.Position, Hydra.Controller.NamedEvaluationMaterialization.Checkpoint.Range, Hydra.Controller.NamedEvaluationMaterialization.Checkpoint.Range.valid, Hydra.Controller.NamedEvaluationMaterialization.Checkpoint.Range.markerOnly, Hydra.Controller.NamedEvaluationMaterialization.Checkpoint.Range.matchesAt, Hydra.Controller.NamedEvaluationMaterialization.Checkpoint.Range.retained, Hydra.Controller.NamedEvaluationMaterialization.Postgres.Scope, Hydra.Controller.NamedEvaluationMaterialization.Postgres.provision, Hydra.Controller.NamedEvaluationMaterialization.Postgres.canonical, Hydra.Controller.NamedEvaluationMaterialization.Postgres.update, Hydra.Controller.NamedEvaluationMaterialization.Postgres.append, Hydra.Controller.NamedEvaluationMaterialization.Postgres.appended, Hydra.Controller.NamedEvaluationMaterialization.Postgres.statement, Hydra.Controller.NamedEvaluationMaterialization.Postgres.position, Hydra.Controller.NamedEvaluationMaterialization.Postgres.readback, Hydra.Controller.NamedEvaluationMaterialization.Postgres.readback_iff, Hydra.Controller.NamedEvaluationMaterialization.Postgres.interrupted")
An original grant identifies the selected journal and producer work independently of the parent request key. The checkpoint checks the producer attempt, source, parsed reports and original lines at consecutive ordinals. It accepts up to 256 reports. A page with no reports can only add a first marker whose count equals the frontier. A marker on a nonempty page can precede the last report.

Provision the report tables once on the named PostgreSQL ledger with a fixed selection policy. The read and update statements check that policy, the ledger identity, the pool binding including mode and the exact original grant, even after release. A successful append requires an acknowledgement of the transaction comparing the predecessor and writing the rows and frontier. A transaction error stays an error. A separate positive readback requires a returned snapshot matching every attempted ordinal and byte, even when a competitor advanced the frontier. The observation grants no authority to start, release or overwrite work.

In `NamedCheckpoint.lean`, an aborted update leaves an empty cursor. A lost acknowledgement after commit leaves the first report. After immediate restart two writers compete for the same successor. An independently writable copy retains the same ledger identity, frontier and first report but differs in the second line under the same name. Readback distinguishes the second lines.

This adapter uses one transaction per action on a protected writer. It requires faithful SQL results and cooperative writers. The caller must establish producer authenticity and obtain realization receipts before appending. The installed scheduler still uses SQLite. PostgreSQL enrollment, prior answers and integration of the report sweep with one registry history remain open.
:::

:::theorem "sqlite-report-admission" (parent := "evaluation-admission-implementation") (uses := "evaluation-replacement-reports, named-report-visit, selection-from-open-prefix") (lean := "Hydra.Controller.NamedEvaluationMaterialization.admittedReader, Hydra.Controller.NamedEvaluationMaterialization.SQLite.Journal.pending, Hydra.Controller.NamedEvaluationMaterialization.SQLite.Journal.accept, Hydra.Controller.NamedEvaluationMaterialization.SQLite.Journal.resume, Hydra.Controller.NamedEvaluationMaterialization.Visit.CheckedPage, Hydra.Controller.NamedEvaluationMaterialization.Visit.required_admission, Hydra.Controller.NamedEvaluationMaterialization.Visit.PollAdmission, Hydra.Controller.NamedEvaluationMaterialization.Visit.poll_admission")
Fix the confirmed grant, work, endpoint and checkpoint. A valid active page returned by the SQLite consumer’s reader either takes a bounded prefix from a pending page with its marker, or follows an empty pending lookup, a live producer reply and successful admission of those rows with the validated marker. The registration loop runs after this poll.

For an active poll, the raw answer determines the returned rows. The normalized marker may come from the cursor. The proof distinguishes a fresh checked admission at the original read from a bounded replay of exact pending rows and its retained marker. A pending reply still needs a protected history connecting it to its original admission.
:::

:::proof "sqlite-report-admission"
Split the reader on the pending lookup. On a miss, the poll’s start, validation and activity conditions exclude every early return for a page. The remaining branch checked the rows and received the admission callback’s acknowledgment.

The SQLite adapter orders acceptance against replacement in the reservation ledger. Under the write lock it compares the policy, exact original grant, frontier, prior marker and winning operation. It stores one pending page with the original lines and logical marker. Even a marker alone requires admission. A released grant can still be the winner. A charged predecessor can already have lost.

The registry can commit before the checkpoint. Recovery reads the pending bytes without polling the producer, including after replacement. Checkpoint publication compares the entire accepted page, records the selected receipts and atomically consumes the exact prefix, retaining any suffix and marker. A wider retry cannot add an unseen report or a later seal.

In `RegistrationPages.lean` a three-row page reaches the registry before an interrupted checkpoint. Replacement precedes the first successful checkpoint. One-row retries preserve the keys and exact lines without contacting the scripted producer. A fresh predecessor row and a marker alone both fail. The {ref "check-report-backlog"}[released-grant fixture] exercises the opposite case.

The proof concerns returned calls. Faithful transactions, protected histories, the original producer attribution and a common writer version remain assumptions. A producer journal commit alone supplies no SQLite admission. Settlement can still use a predecessor seal for its own charge.
:::

:::definition "named-report-checkpoint" (parent := "evaluation-admission-implementation") (uses := "headless-named-evaluation-consumer, selection-from-open-prefix, iets-report-materialization, report-registration-lost-reply, named-sqlite-replay, sqlite-report-admission") (lean := "Hydra.Controller.NamedEvaluationMaterialization.openSweep, Hydra.Controller.NamedEvaluationMaterialization.SQLite.openJournal, Hydra.Controller.NamedEvaluationMaterialization.SQLite.Journal.readRound, Hydra.Controller.DurableQueue.SQLiteCursor.openReportSweep, Hydra.Evaluator.Remote.pollFresh, Hydra.Controller.ReportMaterialization.Core.registerRows")
The optional sweep scans unfinished initial grants even after release. A superseded grant remains eligible only while an accepted page is pending. The {bpref "finite-report-sweep"}[bound on visits] assumes a finite set of possible keys per round and counts successful advances. Each round fixes the highest request ID among initial evaluation grants. Saving that bound with the last visited grant prevents higher IDs from extending the round across restarts. An empty suffix starts a new round, including late grants behind the cursor.

The {bpref "named-report-ledger"}[pinned sweep] checks the reservation history and selection policy inside cursor, inventory and checkpoint transactions. Position and prior reads also check the original grant and assignment, so a different descriptor cannot look like an empty prefix. Each visit rechecks enrollment before reading a bounded page at the durable offset. Verify attempt, source, contiguous ordinals and terminal consistency. Keep the first bytes and ordinal for each segmented name. An acknowledged nonempty append can prompt another visit while the journal is open or its terminal count remains ahead. After a lost reply, the next round reads the durable position.

Advance the report offset with any new terminal marker only after receipts for all selected outputs. Finish at the terminal count. {bpref "named-sqlite-replay"}[SQLite replay] reconstructs ordered requests from successful appends given first-answer lookup. Key recovery after reply loss requires immutable reports and protected histories. Cross-transaction correspondence and eventual visitation under churn remain open.
:::

:::theorem "named-report-drain" (parent := "evaluation-admission-implementation") (uses := "named-report-visit, runtime-page-delivery") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Visit.Observed.sealed_page, Hydra.Controller.NamedEvaluationMaterialization.Visit.Complete, Hydra.Controller.NamedEvaluationMaterialization.Visit.unmarked_incomplete, Hydra.Controller.NamedEvaluationMaterialization.Visit.Contact, Hydra.Controller.NamedEvaluationMaterialization.Visit.Contact.Sealed, Hydra.Controller.NamedEvaluationMaterialization.Visit.eventually_complete")
Fix a selected grant, producer and marker. A successful visit whose validated page carries that new or retained marker must return an append. Below the marker count it appends at least one row. At the count it appends just the marker. Reaching the count without the marker leaves the checkpoint incomplete, even at zero.

Assume the durable offset never decreases or exceeds the marker count and the marker persists once recorded. If the checkpoint stays incomplete, require arbitrarily late such visits starting at the observed position. Assume each corresponding returned append leaves the next observation at least as far as the end of its page and with its marker. Then eventually the checkpoint stays at the exact count with that marker. Neither grant enumeration nor a successful registry receipt establishes these service and storage premises.
:::

:::definition "named-report-batching" (parent := "evaluation-admission-implementation") (uses := "named-report-checkpoint, finite-report-sweep") (lean := "Hydra.Controller.NamedEvaluationMaterialization.openRounds")
The queue provisions the registration source before report visits begin. Each report visit checks the source identities, worker pin, journal mode and allocator range inside its enrollment lookup and selection registration transactions. An unpinned source may acquire the expected pin. The report fixture refuses a different source during enrollment, first registration and exact replay. Identical copies still require deployment fencing, and the report ledger needs its own protected history.

The {ref "check-report-backlog"}[native scheduler fixture] commits fifteen pages starting at ordinal four, checks every report and recovers the late selection at ordinal 483. On the measured replay two inventory batches committed eight and seven pages. These observations supply neither a guaranteed page size nor a bound on elapsed time.
:::

The {bpref "durable-run-verdict"}[browser verdict] concerns successful evaluation, accounting and the exact selected builds. The gateway can replay the retained evaluator journal independently of the scheduler’s report copy. In a full release comparison both displays succeeded with seven selected builds each while both scheduler offsets were still below 50,000 of 83,739 reports. This does not establish {bpref "named-report-drain"}[checkpoint completion].

### Retrying materialization from an open journal

:::definition "iets-report-materialization" (parent := "recoverable-dispatch-implementation") (uses := "report-materialization-contract, remote-evaluation-cursor") (lean := "Hydra.Controller.ReportMaterialization.Core.step, Hydra.Controller.ReportMaterialization.step")
Given reader, interpretation, job observation, selection and evidence functions, register from first accepted binding with original source and ordinal. Equal later jobs preserve registrations. Overlap requires exact record replay. The evaluator cursor retains original lines. Job equality compares derivation and output mapping regardless of order.

Advance cursor and table only after registry confirmation of every page selection. Replay can recover committed keys after uncertain replies.

Exact receipts immediately permit guarded dispatch. Later same-page conflict prevents checkpoint advancement without invalidating earlier attribution or eligibility. At observable termination, conflict rejects report accounting regardless of producer exit. {bpref "jobset-gateway-transport-refinement"}[Gateway correspondence] remains open.
:::

:::theorem "open-report-materialization" (parent := "recoverable-dispatch-implementation") (uses := "protected-journal-pull, iets-report-materialization, ordered-runtime-retry, ordered-runtime-selection") (lean := "Hydra.Controller.ReportMaterialization.Streaming.OpenPull, Hydra.Controller.ReportMaterialization.Streaming.OpenPull.poll, Hydra.Controller.ReportMaterialization.Streaming.recover, Hydra.Controller.ReportMaterialization.Streaming.receipt_at")
Retry one Iets row from the same open checkpoint under fixed selection and evidence. Both raw reads must match successful unmarked pulls with identical authority setting, attempt and next ordinal. Given matching protected input encoding and valid decoding, each poll appends that event and advances once without sealing.

Suppose registration raises an I/O error and retry succeeds. Assume model-consistent registry and callback observations. The interrupted intent must have a positive registration whose key survives retry. The output belongs to a newly observed matching job. Retry returns the preceding registration pairs in order, followed by that intent and key. The prefix distinguishes repeated occurrences.
:::

Reply loss alone cannot establish whether this caller allocated the key. Raw read and pull agreement is assumed. Input identity, durable checkpoint write, dispatch and the {bpref "named-report-checkpoint"}[named sweep] remain adapter obligations.
