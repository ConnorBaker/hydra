import HydraQueueSQLite.DurableQueue.Cursor
import HydraQueue.NamedEvaluationConsumer
import HydraQueueSQLite.NamedEvaluationConsumer
import HydraQueueSQLite.NamedEvaluationMaterialization
import HydraQueueLaws.NamedEvaluationConsumer.JoinedRetry
import HydraSystemLaws.Queue.NamedEvaluationMaterialization.History
import HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Visit
import HydraQueueSQLiteLaws.NamedEvaluationMaterialization.OpenPrefix
import HydraSystemLaws.Queue.NamedEvaluationMaterialization.Recovery
import HydraEvaluationNixCacheLaws.ManagedIets.JoinReceipt
import HydraSystemLaws.EvaluationRpc.Start.Observation
import HydraEvaluationRpcLaws.Page.Observation
import HydraEvaluationRpcLaws.ReportRanges.Fallback
import HydraEvaluationRpcLaws.ReportRanges.Origin
import HydraEvaluationRpcLaws.ReportRanges.Serving
import HydraRegistryPostgres.RealizationRegistration
import HydraRegistry.RealizationHandoff
import HydraAdmission.RemoteEvaluationWork.Descriptor
import HydraAdmissionRpc.RemoteEvaluationWork.Grpc
import HydraAdmission.RemoteEvaluationWork.NamedCapacity
import HydraSystemLaws.Evaluation.IetsDiscovery
import HydraSystemLaws.Evaluation.UnrestrictedDiscovery
import HydraSystemLaws.EvaluationRpc.LargeRecordTransport
import HydraSystemLaws.Profiles.ManagedObservation
import HydraSystemLaws.Registry.RemoteEvaluationWork.NamedCapacity.Restart
import HydraSystemLaws.RemoteEvaluationWork.NamedCapacity.Boundary
import HydraSystemLaws.RemoteEvaluationWork.NamedCapacity.Restart
import HydraSystemLaws.Web.Jobsets.ShardRuntime
import HydraRegistryLaws.RemoteEvaluationWork.NamedCapacity.Settlement
import HydraQueue.ReportMaterialization.Core
import HydraRegistrySQLite.RealizationRegistration
import HydraRegistryShardSQLiteLaws.ShardAuthority.Recovery
import HydraRegistryShardSQLiteLaws.ShardAuthority.Refinement
import HydraRegistryShardSQLiteLaws.ShardAuthority.SQLite
import HydraNixApi.DerivationEvidence
import HydraNixApi.Outputs
import HydraNixLaws.Iets
import HydraEvaluationLaws.ReportRanges.Reader
import HydraEvaluationNixCache.IetsBackend
import HydraEvaluation.IetsInventoryJournal.Partition
import HydraEvaluationNixCache.IetsJournal
import HydraEvaluationLaws.IetsStats
import HydraIngestion.Ingestion
import HydraEvaluationNixCache.InputStaging
import HydraEvaluationSQLite.JournalAuthority
import HydraEvaluationLinux.ManagedIets
import HydraEvaluationLinux.ManagedIets.Detached
import HydraEvaluationLinuxLaws.Runtime.ManagedIets.Replay
import HydraEvaluationPostgres.Protected
import HydraEvaluationApi.Prelaunch
import HydraEvaluationNixCache.Profiles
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
import HydraWebGatewayLaws.Jobsets.ShardReattachment
import VersoBlueprint
import VersoManual
import HydraQueuePostgresLaws.NamedEvaluationConsumer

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
  * {bpref "iets-evaluation-backend"}[Iets stream]
  * Output path may be unknown.
* * Capture
  * {bpref "durable-jobset-evaluator-adapter"}[Attempt journal]
  * A prefix need not cover all jobs.
* * Replay
  * {bpref "qualified-acknowledged-range"}[Page and range reads]
  * Requires one stable history.
* * Merge
  * {bpref "sqlite-static-shard-recovery"}[Shard frontier]
  * Ownership restricts eligible reports.
* * Dispatch
  * {bpref "headless-named-evaluation-consumer"}[Named capacity]
  * Release needs quiescence.
* * Export
  * {bpref "producer-publication-before-append"}[Derivation publication]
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

:::definition "iets-evaluation-backend" (parent := "evaluator-backend") (uses := "evaluator-report-interface, scoped-cpu-accounting") (lean := "Hydra.Evaluator.Iets.Report, Hydra.Evaluator.Iets.parseLine, Hydra.Evaluator.Iets.run, Hydra.Evaluator.Iets.backend, Hydra.Evaluator.IetsStats.Observation, Hydra.Evaluator.IetsStats.observations, Hydra.Evaluator.Usage.Execution, Hydra.Evaluator.Usage.observeLinuxCgroup")
The Iets adapter decodes one JSON line per observation—either a job (segmented attribute path, derivation path, and named outputs with optional paths) or an error (attribute path, diagnostic, and fatal flag)—pairing each streamed event with its original line while waiting for consumer confirmation before reading the next line.

* Malformed lines or callback errors halt consumption; earlier accepted reports survive even if the process later exits unsuccessfully, and `Iets.run` returns the exit outcome separately.
* Per-attribute cost metrics (`IetsStats.Observation`) and Linux `cgroup` usage (`Usage.observeLinuxCgroup`, recording CPU microseconds and peak charged memory for a dedicated terminated cgroup) remain explicit when absent and replay identically from committed pages.
:::

## From reported costs to discovery evidence

:::theorem "iets-controlled-discovery" (parent := "evaluator-backend") (uses := "accepted-report-prefix, job-membership, iets-partition-report-tree") (lean := "Hydra.Evaluator.Ingestion.ReportTable.interpret_offer, Hydra.Controller.PositiveDiscovery.Citation.record_lookup, Hydra.Evaluator.IetsInventoryJournal.Sealed.requireClosure_cited, Hydra.Evaluator.IetsInventoryProfile.Manifest.check_discovery")
Hash-table report ingestion refines open-prefix offer and completion semantics (`ReportTable.interpret_offer`), so a materialized open prefix suffices to cite each positive job by attempt, immutable journal binding, first ordinal, and exact accepted answer (`Citation.record_lookup`). For controlled single-partition launches, pinning a stock `nix-instantiate` manifest before Start and supplying the finite dependency table lets `requireClosure_cited` and `Manifest.check_discovery` prove pointwise discovery agreement on all reachable requested paths, citing each job's physical journal row and original bytes.

* *Traversal & aggregate limits.* A single-journal check neither reconstructs undeclared aggregate edges nor inspects skipped/erroring branches; in `IetsInventoryLive.lean`, `--force-recurse` is needed to report `blocked.hidden` when `blocked.recurseForDerivations` throws, and missing a transitive dependency row or diagnostic blocks closure checks even when the aggregate root appeared.
* *Controlled profile pin.* `IetsControlledInventory.py` and `IetsContext.lean` restrict controlled manifests to pure, IFD-disabled top-level `[a-z]+` derivations with one `out` output; substituting another invocation's manifest or tampering with retained rows fails on SQLite reopen.
:::

:::theorem "iets-discovery-refinement" (parent := "evaluator-backend") (uses := "iets-evaluation-backend, iets-controlled-discovery, absence-requires-coverage") (lean := "Hydra.Evaluator.Iets.Discovery.prefix_without_coverage_unknown, Hydra.Evaluator.Iets.Discovery.refines_actual_snapshot")
Sealing an open `ReportTable` without an independent coverage certificate (`none`) yields `.unknown` rather than `.absent` for every unreported path (`prefix_without_coverage_unknown`). When emitted reports are sound for the actual snapshot denotation and complete on a verified coverage certificate `cert` (excluding ancestor traversal errors and unexpanded aggregates), sealing with `some cert` refines the actual snapshot pointwise on `cert` while preserving the original source observation and every previously accepted job or diagnostic (`refines_actual_snapshot`).
:::

:::proof "iets-discovery-refinement" (uses := "iets-controlled-discovery, accepted-report-preservation")
Both claims rewrite through `ReportTable.interpret_finish`. For `prefix_without_coverage_unknown`, `Discovery.lookup_unknown_iff` and `Prefix.finish_lookup_absent_iff` rule out `.absent` when coverage is `none`. For `refines_actual_snapshot`, `Prefix.finish_preserves_source_and_reports` preserves the source, `Discovery.lookup_report_iff` preserves every reported answer (matching `actual` by soundness), and completeness forces `actual name = none` on unreported paths inside `cert`, giving `.absent` by `Prefix.finish_lookup_absent_iff`.
:::

:::theorem "iets-derivation-correspondence" (parent := "evaluator-backend") (uses := "iets-controlled-discovery, iets-evaluation-backend") (lean := "Hydra.Evaluator.DerivationEvidence.Request.agrees_iff, Hydra.Evaluator.DerivationEvidence.Observation.uniqueEntry, Hydra.Evaluator.DerivationEvidence.Observation.uniqueOutput, Hydra.Evaluator.Outputs.agrees_iff")
Version 4 derivation JSON decoding (`DerivationJson.decode`) preserves store basenames, output forms, source dependencies, and requested outputs throughout nested input derivations. For an accepted job output, querying the reported derivation in the declared store namespace identifies a unique matching graph entry and output declaration, agreeing with the request precisely when any candidate literal matches the declared literal (`Request.agrees_iff`, `Outputs.agrees_iff`).
[iets command reference](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/docs/reference/commands.md) [Derivation JSON](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/api/drvshow.rs)

* Floating outputs require realization to resolve their path, repeated output names (even one literal and one unresolved) fail in both orders, and the {bpref "native-http-historical-publication"}[display check] applies the same agreement rule.
:::

## Source placement

Iets reads the root on the evaluator host. The worker can {bpref "durable-jobset-evaluator-adapter"}[stage it before launch]. The {ref "verification"}[Nixpkgs VM] stages two fixed-output snapshots by revision and hash. Each classic `eval-jobs` capture binds its source and selection. The guest supplies path and revision metadata to `pkgs/top-level/release.nix` and selects two native package jobs and the tarball.

* `eval-jobs --flake` — supply a local root and complete matching lock. Local `git+file:` at an explicit revision also works. Iets can fetch locked remote dependencies after opening the root. [Root and lock rules](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/docs/reference/flakes.md#L11-L74) [Command mode selection](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/cli/jobs.rs#L274-L301)

* `--eval-store daemon` (default) — selects the instantiation and supported import-from-derivation endpoint. Even a remote endpoint leaves evaluation in Iets. Instantiation registers the derivation and input closure before reporting. `--gc-roots-dir` installs roots. The fixture uses the guest daemon, separate roots per attempt and disables import from derivation. Another store can build after {bpref "nix-exact-publication-selection"}[handoff]. [Evaluation defaults](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/cli/jobs.rs#L93-L154) [Import-from-derivation store](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/cli/jobs.rs#L302-L333) [Instantiation and roots](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/jobs/instantiate.rs#L63-L127)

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

:::definition "durable-jobset-evaluator-adapter" (parent := "journal-evaluator-implementation") (uses := "durable-evaluation-journal, evaluator-report-interface, iets-evaluation-backend, nix-cited-publication-bridge, named-report-checkpoint") (lean := "Hydra.Evaluator.Capture.run, Hydra.Evaluator.SQLiteJournal.openJournal, Hydra.Evaluator.PostgresJournal.openProtected, Hydra.Evaluator.IetsJournal.capture, Hydra.Evaluator.Profiles.journalBinding, Hydra.Web.Jobsets.DurableEvaluator, Hydra.Evaluator.Profiles.Service.start, Hydra.Evaluator.InputStaging.Route.stage, Hydra.Evaluator.JournalAuthority.SQLite.openDatabase")
Durable evaluation binds each attempt to an explicit input, 32-byte OS-random operation token, profile bytes, and journal identity before launch (`Capture.run`, `Profiles.journalBinding`), committing every report line atomically before returning to the producer and leaving uncertain writes, truncated streams, or I/O faults open for fresh replacement attempts.

* *Backends & authority binding.* SQLite journals (`SQLiteJournal.openJournal`) and provisioned random-ID journals (`JournalAuthority.SQLite.openDatabase`) check position/terminal count and identity in single transactions; protected PostgreSQL journals (`PostgresJournal.openProtected`) bind a libpq service/epoch row, take shared authority locks across concurrent attempt writes and repeatable-snapshot reads, and require advancing the epoch after excluding any stale writer.
* *Adapter routing & input staging.* `DurableEvaluator` dispatches direct or {bpref "detached-managed-evaluator-capture"}[managed] `iets` or `nix-eval-jobs` profiles through one session checking full receipts and attributed sources; `InputStaging.Route.stage` binds one `/nix/store` root, SHA-256 NAR hash, and byte size, verifying closures before copying to the evaluator daemon on fresh Begin and skipping transfer on replay.
:::

## Starting a producer and recovering its binding

:::theorem "managed-start-recovery" (parent := "journal-evaluator-implementation") (uses := "unary-reply-observation, evaluation-start-binding, evaluation-recovery-confirmation, async-evaluation-start-projection, prelaunch-winner") (lean := "Hydra.Evaluator.Grpc.Start.Legacy.accepted, Hydra.Evaluator.Grpc.Start.Authority.accepted, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.recovered, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Grpc.lost")
Each unary `Start` / `StartAtAuthority` / `Prelaunch` call uses a fresh isolated socket and monotonic deadline (`Grpc.Endpoint.callBefore`), validating {bpref "unary-reply-observation"}[status envelopes], nonempty profile bindings, and 32-byte operation tokens locally before reaching transport. Distinct tokens yield injective attributed journal sources (`journalBinding_attributed_eq`).

* *Legacy & authority Start traces.* Paired handler admissions project to the journal begin rule (`Start.Legacy.accepted`, `Start.Authority.accepted`); on `StartAtAuthority`, `notFound` means missing/unusable binding with unchanged state, while `failedPrecondition` separates authority mismatch, binding mismatch, and journal conflict (`Start.Authority.retained_conflict`).
* *Managed recovery & lost replies.* For decoded charged descriptors, protected named-capacity Begin checks winning grant receipt and exact dispatch before calling the authority-indexed adapter (`Restart.recovered`). If a transport timeout or error hides a committed Begin (`Restart.Grpc.lost`), retrying the identical proposal at the same authority reports `existing` (or observes a prelaunch seal), whereas changing the token returns `failedPrecondition`.
* *Counterexamples (`EvaluatorGrpcDeadline.lean`).* Legacy replies omit the binding and accept substituted withheld admissions on fresh connections; qualified clients reject mismatched bindings, while split pre-use journal copies with the same authority name can still admit duplicate `existing` replays without independent history continuity.
:::

:::theorem "evaluation-start-transport-refinement" (parent := "journal-evaluator-implementation") (uses := "managed-start-recovery, evaluation-start-binding, async-evaluation-start-projection, sqlite-static-shard-recovery") (lean := "Hydra.Evaluator.Profiles.Service.managed_admission, Hydra.Evaluator.Grpc.Start.Authority.failed_precondition, Hydra.Evaluator.Grpc.Start.Authority.unavailable, Hydra.Evaluator.Grpc.Start.Authority.transport_refinement")
Authority-qualified `Start` transport refinement links managed profile admission (`Profiles.Service.managed_admission`) to the gRPC transport observation (`Start.Authority.transport_refinement`), classifying `failedPrecondition` refusals (`failed_precondition`) and `unavailable` transport outcomes (`unavailable`) while preserving immutable profile and journal bindings across admissions, replays, and failures.
:::

## Reading pages and reconstructing large reports

:::definition "grpc-evaluation-journal-page" (parent := "journal-evaluator-implementation") (uses := "durable-evaluation-journal, bounded-page-delivery-refinement") (lean := "Hydra.Evaluator.SQLiteJournal.readBounded, Hydra.Evaluator.Grpc.readPage, Hydra.Evaluator.Grpc.readRetainedReport, Hydra.Evaluator.SQLiteJournal.reportChunks, Hydra.Evaluator.SQLiteJournal.terminalChunks, Hydra.Evaluator.SQLiteJournal.recordChunks, Hydra.Evaluator.SQLiteJournal.openSourceChunks, Hydra.Evaluator.PostgresJournal.Protected.readBounded, Hydra.Evaluator.Remote.Cursor.acceptPage")
Unary journal reads enforce HTTP 200, protobuf gRPC framing, a 64 KiB framing headroom, and bounded page replies (up to 256 rows fitting 4 MiB with source and terminal marker) in single repeatable SQLite or PostgreSQL transactions (`SQLiteJournal.readBounded`, `PostgresJournal.Protected.readBounded`), shrinking limits on `RESOURCE_EXHAUSTED` and falling back to 1 MiB ranged `ReadBlobChunk` / `ReadBlobChunkAtAuthority` pulls up to `reportReconstructionBytes` (default 16 MiB) without advancing the cursor.

* *Range kinds.* Report chunks assemble oversized single reports; terminal ranges reconstruct sealed empty pages exceeding 4 MiB (`terminalChunks`); record-component ranges (`recordChunks`) acquire source, report, and optional outcome separately with SHA3-256 (SQLite) or SHA-256 (PostgreSQL) snapshots; open-source ranges (`openSourceChunks`) reconstruct oversized empty open pages.
* *Cursor & stability.* `Remote.Cursor.acceptPage` checks attempt and source, retains the first observed seal across subsequent unmarked replies, and advances only after complete reconstruction; an initially open pull stays open even if a seal arrives mid-pull.
:::

:::theorem "qualified-acknowledged-range" (parent := "journal-evaluator-implementation") (uses := "grpc-evaluation-journal-page, managed-start-recovery, bounded-page-delivery-refinement, protected-authority-promotion-history, ordered-range-session, evaluation-report-before-start-reply, remote-evaluation-page-session, report-inbox-exact-retention, evaluation-replacement-reports, web-shard-orchestration") (lean := "Hydra.Evaluator.Remote.Poll.fresh, Hydra.Evaluator.ReportRanges.History.protected_pull, Hydra.Evaluator.Grpc.Fallback.acknowledged, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Grpc.resumed_producer")
Across bounded page polls and ranged fallbacks (including one `UNAVAILABLE` retry at positive byte offsets and limit-halving fallback down to 1), paired handler replies serving snapshots above a common protected cut reconstruct the exact acknowledged source, report bytes, and byte-zero terminal seal (`Poll.fresh`, `History.protected_pull`, `Fallback.acknowledged`).

* *Byte coverage, SQLite/PostgreSQL slices & verification.* Every byte position in a reconstructed report or component maps uniquely to one accepted chunk reply; SQLite/PostgreSQL guarded queries reject missing rows/gaps and preserve exact prefixes across epoch promotion; callers with independent expected-page hashes can guard polls with `verifyPage`.
* *Prefix, inbox & restart recovery.* Across resumed readers, `Remote.Poll` appends consecutive ordinals from the cursor, {bpref "report-inbox-exact-retention"}[inbox retention] becomes ready iff the seal and all positions arrive, replacement comparison checks prefixes from zero, and retrying a lost managed Start recovers the producer and `pollFresh` report row (`Restart.Grpc.resumed_producer`).
* *Counterexamples (`EvaluatorReportChunks.lean`, `EvaluatorOpenSource.lean`).* Unprotected writable copies with matching authority, seal, and length can splice `[x, y]` from `[x, x]` and `[y, y]` or serve altered bytes under matching fingerprints; record-component SHA3-256 checks catch mid-report copy switches, while single-history continuity remains a deployment obligation.
:::

:::theorem "grpc-evaluation-large-record-transport" (parent := "journal-evaluator-implementation") (uses := "qualified-acknowledged-range, managed-start-recovery") (lean := "Hydra.Evaluator.Grpc.Page.paired, Hydra.Evaluator.Grpc.Qualified.associated_blob, Hydra.Evaluator.Grpc.RecordRange.Calls.assembled, Hydra.Evaluator.Grpc.RecordRange.large_record_transport_refinement")
Large-record gRPC transport refinement pairs page replies with their originating requests (`Page.paired`), associates qualified blob ranges with their retained journal history (`Qualified.associated_blob`), assembles ranged component calls into the complete record (`RecordRange.Calls.assembled`), and links bounded reconstruction, open/terminal/record ranges, and observed seals back to the underlying journal (`large_record_transport_refinement`).
:::

## Publishing an evaluator's derivations

:::theorem "producer-publication-before-append" (parent := "journal-evaluator-implementation") (uses := "durable-jobset-evaluator-adapter, iets-derivation-correspondence, nix-exact-publication-selection, detached-managed-evaluator-capture") (lean := "Hydra.Evaluator.ManagedIets.Detached.beforeAppend_selected")
With managed SQLite or protected PostgreSQL opt-in publication enabled, any append verdict returned for a positive report at a selected job name occurs only after the derivation's output declarations are checked and its closure is copied to the configured cache, recursively verified, and signed (`beforeAppend_selected`).

* *Failure, repair & startup sweep.* Export failure preserves the journal report (or leaves an open Begin with no reports in `ManagedPostgresEvaluator.lean`) and permits continuation; lost append replies can skip export, while `--repair-publication` (`DerivationPublication.Repair.run`) and `repairPublicationOnStartup` (`SQLite.sweep`, scanning ≤64 coordinates per batch up to initial max row ID without mutating the journal) republish historical positives checked against the protected journal identity. See the {ref "scheduled-web-checks"}[two-host test] and {ref "producer-cache-deployment"}[deployment obligations].
:::

# Durable shard discovery

:::group "shard-discovery-implementation"
Durable shard discovery
:::

:::theorem "sqlite-static-shard-recovery" (parent := "shard-discovery-implementation") (uses := "durable-jobset-evaluator-adapter, managed-start-recovery, qualified-acknowledged-range, snapshot-placement-validation, evaluation-shard-session, scoped-shard-frontier, evaluation-shard-publication, canonical-shard-report-citation, shard-assembly-with-history, scoped-discovery-coverage, absence-requires-coverage") (lean := "Hydra.Controller.ShardAuthority.SQLite.static_recovery, Hydra.Controller.ShardAuthority.Materialize.protected_reconcile, Hydra.Controller.ShardAuthority.Refinement.covered_checkpoint, Hydra.Controller.ShardAuthority.Sealing.Observation.certify_reconciles_positives")
Bounded-hash shard placement assigns each chunk and path prefix to one owner once split depth is reached, binding static profiles, operation tokens, and numbered replacement attempts (`chunk + expectedEpoch * count + 1`). SQLite checkpoint reads (`SQLite.static_recovery`) preserve earlier receipts, fresh command IDs, and first-positive citations across compatible replacements and epoch advances, reconciling selected jobs against the realization registry (`Materialize.protected_reconcile`).

* *Replay budget & incremental checkpoint.* `ReplayCheckpoint` probes ordinal zero before loading progress, verifies consecutive decoded suffix pages within the pass row budget (`covered_checkpoint`), and defers cleanly on overflow without advancing or sealing.
* *Parent seal.* Settling every child obligation against its physical journal and checking root coverage certifies positive lookup (`certify_reconciles_positives`), leaving unlisted names unknown unless certified; in `ShardAuthority.lean`, `ShardRestart.lean`, `ShardOpening.lean`, and `ShardReplayCheckpoint.lean`, missing peers, whitespace changes, stale epochs, or alternating journal histories block certification. Follow the {ref "upgrade-shard-registry"}[registry upgrade procedure] for ordered capture.
:::

:::theorem "iets-partition-report-tree" (parent := "shard-discovery-implementation") (uses := "iets-evaluation-backend, sqlite-static-shard-recovery, absence-requires-coverage, exact-discovery-inventories") (lean := "Hydra.Evaluator.Iets.controlled_spawn, Hydra.Controller.ShardAuthority.IetsCoverage.Manifest.certify_requires_positive, Hydra.Evaluator.IetsInventoryJournal.Sealed.cover_sound, Hydra.Evaluator.IetsInventoryJournal.partitionTree_sound")
For controlled v2 launches (`IetsContext`), verifying source and evaluator NAR hashes via the local daemon before spawning `eval-jobs` in `/` with `IETS_OFFLINE=1`, IFD disabled, and no inherited environment ensures exact process-constructor fidelity (`Iets.controlled_spawn`), with prelaunch errors recording zero-report refusals.

* *Finite manifest & mixed branch inventories.* Finite manifest certification requires positive citations at every requested name and refuses fatal or prefix diagnostics (`certify_requires_positive`). With `--emit-branch-inventory`, mixed journal projection certifies finite requests (`Sealed.cover_sound`) and whole-partition report trees (`partitionTree_sound`) when overlapping branch inventories, descendant prefixes, and retained positives agree across all pinned chunks (`IetsInventoryProbe.py`, `IetsInventoryJournal.lean`).
:::

:::theorem "iets-unrestricted-discovery-coverage" (parent := "shard-discovery-implementation") (uses := "iets-discovery-refinement, durable-shard-runtime-refinement, iets-partition-report-tree") (lean := "Hydra.Evaluator.IetsInventoryJournal.unrestricted_discovery_coverage")
`IetsInventoryJournal.unrestricted_discovery_coverage` extends closed-partition discovery coverage to unrestricted evaluations under one effective input, accounting for retained same-run inventories, resolved inputs, ancestors, skipped nodes, and aggregate membership when certified by the journal inventory evidence.
:::

:::theorem "durable-shard-runtime-refinement" (parent := "shard-discovery-implementation") (uses := "durable-shard-delegation, sqlite-static-shard-recovery") (lean := "Hydra.Controller.ShardAuthority.ReportRefinement.replacement_across_cut, Hydra.Evaluation.ShardReportIdentity.State.compatible_reuses_registration, Hydra.Controller.ShardAuthority.Delegation.Joint.protected_recovery, Hydra.Controller.ShardAuthority.Delegation.Joint.runtime_discovery_refinement")
Durable shard runtime refinement preserves report identity across compatible replacements and epoch cuts (`replacement_across_cut`), reuses existing registrations on compatible replays (`compatible_reuses_registration`), recovers protected joint delegations across restarts and lost replies (`protected_recovery`), and refines concurrent SQLite acceptance, settlement, and sealing to guarded discovery (`runtime_discovery_refinement`).
:::

## Resuming shards through the gateway

:::definition "web-shard-orchestration" (parent := "shard-discovery-implementation") (uses := "detached-managed-evaluator-capture, bounded-page-delivery-refinement, realization-registration-replay") (lean := "Hydra.Web.Jobsets.Sharded.coordinate, Hydra.Web.Jobsets.Sharded.evaluation, Hydra.Web.Jobsets.Sharded.reattach, Hydra.Web.Jobsets.ShardConfig.Reassignment, Hydra.Web.Jobsets.EvaluationAdmission.Producer.checkPages, Hydra.Web.Jobsets.ShardConfig.Plan, Hydra.Web.Jobsets.RemoteConfig.auditShardInventory")
Static partitions reuse durable triggers and realization registration (`Sharded.coordinate`), reconstructing plans and reopening child journals on restart without waiting for all shards.

* *Reattachment & replacement.* Moved listeners reattach (`Sharded.reattach`) by reading ordinal zero (without issuing a fresh Start on a new address) and guarding every streamed page and terminal recheck with `checkPages` against preserved first rows and seals; `ShardConfig.Reassignment` advances one open scope epoch at a time while preserving compatible first citations.
* *Mixed orchestration & read-only audit.* Setting `inventoryRowLimit` enables mixed-profile shard replay and structural inventory checks on seal; `hydra-web --audit-shard-inventory` (`auditShardInventory`) verifies existing triggers read-only against provisioned journal authorities without allocating work or mutating seals (see {ref "check-open-producer"}[guest checks]).
:::

:::theorem "web-shard-runtime-refinement" (parent := "shard-discovery-implementation") (uses := "web-shard-orchestration, detached-managed-evaluator-capture, durable-shard-runtime-refinement") (lean := "Hydra.Web.Jobsets.Sharded.resolved, Hydra.Web.Jobsets.Sharded.moved, Hydra.Web.Jobsets.Sharded.observed, Hydra.Web.Jobsets.Sharded.web_shard_runtime_refinement")
Web shard runtime refinement ties gateway shard resolution (`Sharded.resolved`), moved listener reattachment (`Sharded.moved`), and page/terminal observations (`Sharded.observed`) back to the fixed per-run parent and child journal histories, preserving shared admission accounting and whole-attempt settlement evidence across retries and restarts (`web_shard_runtime_refinement`).
:::

# Evaluator admission and report processing
%%%
tag := "evaluation-dispatch-adapters"
%%%

## Reserved remote evaluation

:::group "evaluation-admission-implementation"
Remote evaluation admission
:::

:::definition "headless-named-evaluation-consumer" (parent := "evaluation-admission-implementation") (uses := "atomic-reservation-and-grant, recoverable-generation-runner, async-evaluation-start-projection, evaluation-settlement-evidence, postgres-named-capacity-ledger, durable-queue-admission, headless-named-realization-consumer, prelaunch-authority, prelaunch-winner, evaluation-prelaunch-session, evaluation-prelaunch-race, evaluation-recovery-session, evaluation-recovery-confirmation, evaluation-replacement-grant, evaluation-replacement-reports") (lean := "Hydra.Controller.RemoteEvaluationWork.Descriptor.create, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.begin, Hydra.Controller.DurableQueue.SQLiteCursor.openEvaluationSweep, Hydra.Controller.NamedEvaluationConsumer.run, Hydra.Evaluator.Prelaunch.apply, Hydra.Evaluator.SQLiteJournal.readPrelaunch?, Hydra.Controller.RemoteEvaluationWork.Endpoint.grpcProtected, Hydra.Controller.NamedEvaluationConsumer.replace")
`hydra-scheduler execute-evaluations` (`NamedEvaluationConsumer.run`) scans charged named-capacity grants over a {bpref "headless-named-realization-consumer"}[roster-scoped cursor], checking winning receipt and exact current dispatch against the {bpref "web-named-queue"}[scheduled queue] before invoking protected `StartAtAuthority` (`Endpoint.grpcProtected`), and settling via the profile's `ExecutionDecoder` only at confirmed quiescence.

* *Prelaunch fencing & offline readback.* Unused attempts can be atomically bound and sealed against late Starts via canonical uncompressed `Prelaunch` (`Prelaunch.apply`, keyed by attempt and attributed source); `readPrelaunch?` lets the SQLite consumer verify committed zero-report refusals offline ({ref "prelaunch-checks"}[recovery and promotion tests]).
* *Authority indexing & replacement.* Reserved or protected routes index reader, Start, and prelaunch handles by the same authority identity; `hydra-scheduler replace-evaluation` (`NamedEvaluationConsumer.replace`) advances the attempt and rotates operation tokens after verifying the held receipt and open/unused journal state, keeping predecessors charged until released.
:::

## Sharing evaluation capacity across gateways

:::definition "detached-managed-evaluator-capture" (parent := "evaluation-admission-implementation") (uses := "headless-named-evaluation-consumer, remote-jobset-registration-recovery, postgres-routed-transaction, iets-evaluation-backend") (lean := "Hydra.Web.Jobsets.EvaluationAdmission.openSQLite, Hydra.Web.Jobsets.EvaluationAdmission.openPostgres, Hydra.Evaluator.ManagedIets.capture, Hydra.Evaluator.ManagedIets.Detached.Authority.start, Hydra.Evaluator.ManagedIets.Detached.startProtected, Hydra.Web.Jobsets.EvaluationAdmission.Pool.producer")
Shared SQLite (`openSQLite`) and PostgreSQL (`openPostgres`) gateway admission pools enforce producer quotas and authority rosters across gateways and sharded children (`Pool.producer`).

* *Managed cgroup confinement & detached capture.* Managed Linux profiles bind provider (`iets` or `nix-eval-jobs`), ordered arguments, and `--eval-store daemon --option allow-import-from-derivation false --max-jobs 0` into a transient `systemd-cgroup-v2` unit (`ManagedIets.capture`); detached v2 capture (`Detached.Authority.start`, `Detached.startProtected`) hands off private request files to an independent owner that performs SQLite/PostgreSQL Begin, streams reports, records exit code and count, and archives manager cgroup drain joins.
:::

:::theorem "managed-replacement-settlement" (parent := "evaluation-admission-implementation") (uses := "detached-managed-evaluator-capture, managed-start-recovery, headless-named-evaluation-consumer, recording-settled-cpu, scoped-capacity-composition") (lean := "Hydra.Evaluator.ManagedIets.Detached.Authority.two_owners, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.retired, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Grpc.Overlap.released, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Restart.Grpc.completed")
Under one preserved begin/prelaunch history, competing detached owners serialize on their journal write transactions so at most one matching binding admits and later owners or changed tokens report `existing` or `conflict` (`Authority.two_owners`), with `Detached.Authority.seal_acknowledged` tying sealed outcomes to that winning begin.

* *Exit/join evidence & replacement settlement.* Helper exit receipts and archived cgroup joins bind unit, invocation, attempt, source, provider, count, and exit code (`ManagedEvalJobs.lean`); settlement keeps charges held until confirmed whole-cgroup drain or zero-report prelaunch retirement (`NamedCapacity.retired`), and overlapping replacement adds successor demand within headroom while releasing only the settled or retired predecessor (`Overlap.released`, `Overlap.completed`).
* *VM & counterexample evidence.* The `managed-iets-evaluator` `x86_64-linux` VM retained the original charge while a `/dev/null` descendant outlived the launcher until cgroup drain; copying an unsealed SQLite journal before Begin lets a fork falsely report a rival seal without updating the original journal.
:::

:::theorem "postgres-evaluation-turnover" (parent := "evaluation-admission-implementation") (uses := "headless-named-evaluation-consumer, managed-replacement-settlement, joined-attempt-resolution, headless-named-realization-consumer, authority-call-retry, web-named-queue, postgres-named-capacity-ledger, authority-history-safety") (lean := "Hydra.Controller.NamedEvaluationConsumer.JoinedRetry.transferred, Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.transferred, Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.transferred_recovers, Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.Successor.Retirement.retired")
An explicit retry inspection proposes a successor only on a sealed, quiesced, joined command failure with abstention/retry permission, excluding any already-claimed key, generation/operation, or same-journal `(invocation, attempt)` / token (`JoinedRetry.transferred`).

* *PostgreSQL turnover & CLI reconciler.* Under `READ COMMITTED` locks over the proposal and grant tables, `Postgres.Retry.transferred` transfers the exact charged vector to the successor and inserts a paired immutable citation enabling offline receipt recovery across lost replies (`transferred_recovers`), visited separately by the explicit successor visitor and cancellable via prelaunch fence or joined quiescence (`Retirement.retired`).
* *Operator commands.* `nix run .#hydra-evaluation-reconciler-postgres --` exposes `--retry-evaluation`, `--visit-retry-successor`, and `--cancel-retry-successor` (with `reportReconstructionBytes` defaulting to 16 MiB); exercised in `JoinedEvaluationRetry.lean`, `PostgresEvaluationTurnover.lean`, and the {ref "managed-iets-retry-check"}[stock Iets Linux guest].
:::

:::theorem "managed-evaluator-execution-boundary" (parent := "evaluation-admission-implementation") (uses := "managed-replacement-settlement, postgres-evaluation-turnover, worker-settlement-quiescence") (lean := "Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Sent.command, Hydra.Controller.RemoteEvaluationWork.NamedCapacity.execution_boundary_refinement")
Named-capacity execution boundary refinement binds each sent command to its exact grant and launch permission (`Sent.command`) and preserves reservation, protected journal, and manager continuity through failure, retirement, and overlapping replacement (`execution_boundary_refinement`), keeping both overlapping charges held within capacity until each attempt's own settlement.
:::

## Realization registration from reports

:::definition "named-report-checkpoint" (parent := "evaluation-admission-implementation") (uses := "headless-named-evaluation-consumer, qualified-acknowledged-range, cited-realization-results, selection-registration-interface, realization-registration-replay, report-materialization-contract, jobset-recovery-no-skip") (lean := "Hydra.Controller.RealizationHandoff.recover, Hydra.Controller.SQLiteRealizationRegistration.openRegistration, Hydra.Controller.PostgresRealizationRegistration.openRegistration, Hydra.Controller.NamedEvaluationMaterialization.openSweep, Hydra.Controller.NamedEvaluationMaterialization.openRounds, Hydra.Controller.ReportMaterialization.Core.step")
SQLite and PostgreSQL realization registries (`openRegistration`, `RealizationHandoff.recover`) assign each adapter an exclusive request-ID range and check exact origin and evidence to allocate or idempotently recover keys across reply loss and authority switches.

* *Bounded report sweep & batching.* `NamedEvaluationMaterialization.openSweep` and `openRounds` scan unfinished initial grants (plus superseded grants with pending accepted pages) up to each round's highest request ID, verifying source, worker pin, mode, and policy inside enrollment and registration transactions before advancing the checkpoint (`ReportMaterialization.Core.step`).
* *Streaming boundary.* Registers first-seen selected outputs before advancing cursor and report table, halting checkpoint advance on same-page conflicts while preserving prior registrations ({bpref "jobset-gateway-transport-refinement"}[gateway correspondence] covers the HTTP boundary under its stated assumptions; see {ref "check-report-backlog"}[native scheduler fixture]).
:::

### Selecting and checkpointing named reports

:::theorem "sqlite-report-admission" (parent := "evaluation-admission-implementation") (uses := "named-report-checkpoint, qualified-acknowledged-range, report-registration-checkpoint, accepted-report-prefix, named-report-visit, ordered-runtime-retry, ordered-registration-correspondence, postgres-named-capacity-ledger, recoverable-generation-runner") (lean := "Hydra.Controller.NamedEvaluationMaterialization.OpenPrefix.offered_iff_required, Hydra.Controller.NamedEvaluationMaterialization.Visit.poll_admission, Hydra.Controller.NamedEvaluationMaterialization.Visit.History.recovered, Hydra.Controller.NamedEvaluationMaterialization.Visit.eventually_complete")
Open-prefix classification offers exactly one registration intent per newly seen segmented name carrying a requested output—even with unresolved paths—and preserves earlier diagnostics (`OpenPrefix.offered_iff_required`). On each SQLite consumer visit (`Visit.poll_admission`), an active page either replays a pending admitted page or commits a fresh bounded prefix against the reservation ledger before running registrations, rejecting partitioned profiles from ordinary checkpoints.

* *Crash recovery, readback & drain.* Across registration I/O errors, lost replies, and checkpoint append failures, linearized visit histories preserve exact ordinals, evidence, and allocated keys (`Visit.History.recovered`), distinguishing commit from rollback via position readback (`RegistrationPages.lean`, {ref "check-report-backlog"}[released-grant fixture]); persistent non-decreasing visits with a retained seal eventually reach the exact terminal count (`Visit.eventually_complete`).
* *PostgreSQL checkpoint & open-pull recovery.* The PostgreSQL checkpoint adapter commits up to 256 consecutive reports per transaction against pinned ledger identity and grant; single-row open-journal streaming (`ReportMaterialization.Streaming.recover`) recovers interrupted registration keys in exact prefix order, while browser {bpref "scheduled-evaluator-selection"}[run verdicts] still read the evaluator journal directly.
:::
