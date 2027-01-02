# Hydra implementation and verification handoff

For the current checkout, start with the [roadmap and generated open-claim index](../manual/HydraDocs/Roadmap.lean#L111),
[recovery contracts](recovery-contracts.md) and [verification instructions](../manual/HydraDocs/Verification.lean).
The rendered roadmap lists every `open-obligation` from the Blueprint. A checked implication does not
establish that a deployment supplies its premises. Use `lake exe vbp query --site _out/site/html-multi status LABEL`
after building the manual to inspect a claim, and check the provider assumptions in its statement.

The [observation-boundary study](observation-boundaries.md) asks which state can be derived, which
operations commute and what service a pending call is owed. It includes a runnable Lean characterization,
a named-queue stall and PostgreSQL experiments. The [implementation follow-up](observation-boundaries.md#implementation-follow-up-2026-12-30-parent-c5bde5aaa)
adopts explicit [pinned SQLite retirement](../manual/HydraDocs/Deployment/Queue.lean#L24), exact guarded completion
and the locked-tag PostgreSQL replay variant. The [wait register](postgres-progress.md) distinguishes rejected
optimizations from the reproduced launch-store reopen cycle (L10). Neither route loss nor a read-only proposal observation authorizes withdrawal.

The [L5](postgres-progress.md#l4-and-l5--waiting-for-a-writer-versus-losing-its-reply), [L6](postgres-progress.md#l6-and-l7--recovery-cuts) and [L14](postgres-progress.md#l14--returned-actor-did-not-identify-the-inserted-occurrence) entries distinguish a consumed execution claim, an interrupted copy and a changed insertion. The [operator procedure](../manual/HydraDocs/Deployment/Queue.lean#L126) requires the original admitted supervisor and protected boundary. [Restart evidence](../manual/HydraDocs/Deployment.lean#L287) now ties recovery and progress to one successor. Forecast comparisons validate the full projected reply before reusing original offers. A grouped PostgreSQL observation shares one generation header; an earlier assignment retains its own charge.

## Checking the premises together (parent `700661c0c`)

The manual challenges cited theorems for direct contradictions. It cannot establish reachability.
Run the [standalone proofs and packaged core checks](../manual/HydraDocs/Verification.lean#L85):

- [One-cut handoff](../../lean-tests/control/PromotedService.lean) carries the recovered state into the response proof. [Stopped-writer recovery](../../lean-tests/control/RestartHistory.lean) instead includes a committed unanswered tail. [Partition handoff](../../lean-tests/control/PartitionHandoff.lean) needs a separate supervisor stop.
- [Standing grant](../../lean-tests/control/StandingGrant.lean) supplies an actual unpaid live occurrence on a finite run. [Backend response](../../lean-tests/control/ServiceOpportunity.lean) distinguishes recurring opportunities from unrelated traffic.
- [Trigger replay](../../lean-tests/gateways/ProtectedReplay.lean) checks both handlers on one protected row, including a different-epoch refusal. [Release assembly](../../lean-tests/control/ReleaseValidator.lean) transfers both ties at one receiving cut. [Publication order](../../lean-tests/storage/PublicationOrder.lean) distinguishes a bare epoch check from a guarded update.

These are model cases, not physical deployment evidence. Keep the [provider obligations](recovery-contracts.md) explicit. The change to the signed recovery contract strengthens the supplied order, not the runtime protocol. The forecast proof shares one correspondence over ordered rows. The [offline release checker](../../packages/control/registry/laws/HydraRegistryLaws/Execution/ReleaseValidator.lean) tests support for a complete receipt, not just a key. Repeated deliveries do not change support. Candidate manifests, unlike deliveries, must still agree with multiplicity. Runtime identifiers no longer require a local syntax declaration; use ordinary binders or an existing type name before adding grammar.

## Source-bound observations (parent `fed8cadcb`)

- [Forecasts and roster pricing](../manual/HydraDocs/Implementation/Placement.lean): keep source requests in
  incumbent order, never a second planner index across the reply. Check whole projected alternatives before
  recovering their original charge arrays. Enumerated roster combinations still need joint load checks.
- [Gateway observations](../manual/HydraDocs/Implementation/Controllers.lean): distinguish direct build reads
  from scheduled callbacks. Successful single-journal attachment requires one eligible evaluator. A SQLite decision page binds the
  source position, not the truth of its replies. Historical receipts are not continuing authority.
- [Checkpoint histories](../manual/HydraDocs/Deployment/Evaluators.lean): follow one sequence of keyed
  registrations to the proposed append. Keep batch effects and scheduler return separate.
- [Release assembly](../manual/HydraDocs/Semantics.lean): a missing answer for an otherwise eligible loser
  still prevents a complete verdict. Check every such family before accepting the greatest tied rows.

- [Trigger and historical read](../manual/HydraDocs/Implementation/Controllers.lean#L89): `TriggerResult.registered`
  now takes an explicit optional epoch. Former proofs silently selected `none` while also requiring
  a successful read of that protected receipt at `some epoch`. The native and ordinary scheduled
  proofs now derive agreement. Pass `none` only for a registration without an addressable history.

These are internal Lean API changes. The SQL schemas, deployment configuration and wire formats are unchanged.

## Horizontal reductions since Campaign 30

Follow the observation across its producers, adapters, consumers and laws. Compare the cost of the whole
change, not the size of a wrapper. The [library reuse survey](../manual/library-reuse-evidence.md) and
[Lean 4.38 migration notes](../manual/lean-438-migration.md) distinguish checked correspondences from candidates.

- [Selection and replay](../manual/HydraDocs/Implementation/Controllers.lean#L127): an index must preserve
  first occurrence or the complete ordered subsequence, as appropriate. Batch success accounts for a
  positional registered prefix and callbacks. Do not substitute the sequential proof: a later intent
  can already be durable when an earlier conflict stops callbacks. Read-only accounting can discard its
  old checkpoint before polling; a coordinator promising a retry point cannot.
- [Reservation and completion](../manual/HydraDocs/Implementation/Completion.lean#L85): retirement and
  comparison are alternatives for one immutable operation binding. A row before commit is insufficient.
  Check the native commit result or the adapter's final confirmation; recover uncertain effects by identity.
- [Journal ranges and resource dimensions](../manual/HydraDocs/Implementation/Evaluation.lean#L116):
  the request determines the response type. Validate the wire kind, position and byte bounds separately.
  Reindex charges by name without equating absence to an explicit zero.
- [Worker recovery](../manual/HydraDocs/Implementation/Workers.lean#L173): an acquisition must refer to
  the held winner and exact occurrence. It does not establish physical entry, exit or release.

- [Registry ownership](../manual/HydraDocs/Recovery.lean#L115): check the ordered assignment per shared
  journal or ledger, not per connected component. Binding bytes discard manifest order, preflight does not.
  Inspect generated code too: the old negative separation guard was recomputed inside the field scan.
- [Exact closures](../manual/HydraDocs/Implementation/Stores.lean#L116): mark on discovery, not expansion.
  Reject dangling references even when metadata and the offered answer both omit the target. See the
  manual for Rio Build attribution, including the separate [stepwise SQL test](../manual/HydraDocs/Implementation/Completion.lean#L122).
- [Evidence boundaries](../manual/HydraDocs/Deployment.lean#L251): distinguish intent, authenticated
  reply and sealed roster. A downstream transport must independently retain its original handles and
  establish its writer identity. Loss of a local record does not establish freshness.

- [Nix documents](../manual/HydraDocs/Implementation/Stores.lean#L85): preserve duplicates when indexing. The CLI reads the first;
  checked evidence requires exactly one. Keep the original work and document together through terminal replay.
- [Wire interpretation](../manual/HydraDocs/Implementation/Transports.lean#L67) and [authority replies](../manual/HydraDocs/Implementation/Workers.lean#L133):
  interpret checked fields once. A command fixes the reply type, not the peer, invocation or commitment.
- [Grouped placement](../manual/HydraDocs/Implementation/Workers.lean#L137): share a winner only inside one generation snapshot.
  Keep each comparison and hold, and check the later success receipt independently.

- [Direct first fit](../manual/HydraDocs/Implementation/Placement.lean#L98) and [ordered worker requests](../manual/HydraDocs/Implementation/Stores.lean#L89):
  share the checked ordered observation, not a matrix of mostly zero charges or a repeated set conversion.
  Keep advisory prices, malformed-input behavior, and independent destination checks.
- [Serial capture and raw journal batching](../manual/HydraDocs/Implementation/Evaluation.lean#L104): a stream callback
  needs its own receipt. The overlap law is about final state and contents at one history, not isolation.
- [PostgreSQL waits and transfer recovery](../manual/HydraDocs/Deployment/Queue.lean#L109): distinguish a detected
  cycle, a waiter, a stale progress report and a committed but interrupted producer. Expansion remains fenced.
  Old work retains exactly its old alternatives; compare the complete current roster separately. See the
  [controlled schedules and limitations](postgres-progress.md).

- [Delivery positions and names](../manual/HydraDocs/Semantics.lean#L138): compatibility is a property of
  events. Checkpointed receivers use persistent ordinal and name indexes; the streaming controller’s
  lookup-only report table has different ownership. A repeated name can close a gap without a new offer.
- [Local admission](../manual/HydraDocs/Implementation/Controllers.lean#L65): reuse the accepted binding,
  not an independent interpretation of the event. Keep segmented names and sibling outputs distinct in
  task, priority, attempt and subscriber maps. Serialized durable keys and historical assessments remain
  separate compatibility boundaries.
- [Prepared advice and enrollment](../manual/HydraDocs/Implementation/Placement.lean#L124-L139): a successful
  live batch returns exact first calls from its own capture. Reuse that fact for fresh decisions on a full
  inventory. Recover pending calls against the complete binding; pages need an independent point read even
  for fresh work. The grant must still check its own authority. A missing receipt is not retirement.
- [Registry exchanges](../manual/HydraDocs/Implementation/Controllers.lean#L113): the method fixes the answer
  type. Keep actual callback and receive occurrences, provider ceilings and scope. Protected Lookup transfer
  is not a page theorem; the retained page needs a protected high-water observation and a serving extension.
- [Named delivery](../manual/HydraDocs/Implementation/Stores.lean#L182) and [reply grammar](../manual/HydraDocs/Implementation/Controllers.lean):
  reuse a validation only for its original order. Issuance does not imply a receiver reply.
  Preserve positional wire constraints and the difference between absent and zero.
- [Local jobsets](../manual/HydraDocs/Implementation/Controllers.lean#L79): the local gateway used to
  publish executable selections before parity metadata. A concurrent edit or clone could leave different
  sources visible even after both returned. Unselected reports could also survive deletion and reappear under a
  reused name. Keep one configuration and report roster per live jobset, retaining old catalog slots.
  This is not durable deployment recovery.
- [Measured intervals](../manual/HydraDocs/Implementation/Placement.lean): derive the recording offset from
  the same first read as the profile. Keep source loss, clock stall and failure of the caller’s wait distinct.

The Carbon target is a projection, not a lower bound. Track implementation, services, proofs, manual and
fixtures separately. Compare operations and retained storage, including sparse lookups, copies and extra
allocations. Extensional equality alone does not require an ordered map.

## Historical Campaign 30 handoff

The census, plans and projections below describe their original revisions, **not** the current branch or
an instruction to repeat completed migrations. Consult [AGENTS.md](../../AGENTS.md) for checkout rules.

**Historical checkpoint:** Campaign 30 (`88455320c776b6ed78d8857f67ef4a76248f21a4`) on branch `vibe-coding/denotational-design`

**Cumulative progress vs post-C17 baseline (`b567dd8ef`, `233,895` `.lean` LOC):** **`207,039` LOC (`-26,856` net / `26.6%` of Carbon's `-101,134` whole-repo target `132,761`)**

This directory publishes all previously local-only planning, audit, and campaign-ledger documents into Git so work can resume cleanly on another machine.

## Contents

- [carbon-denotational-derivation-audit.md](./carbon-denotational-derivation-audit.md) — Whole-repo master audit (`1,110 / 1,110` `.lean` files read 1-to-EOF at `b567dd8ef`), Wave 0–4 roadmap, and Conal Elliott critique.
- [carbon-deep-audit/](./carbon-deep-audit/) — Full Stage 1 slice reports (`stage1_slice1.md`..`stage1_slice9_blueprint.md`), Stage 2 validation/cross-slice/critique reports, cross-slice census outputs, and `run_census.py` to regenerate raw indices deterministically.
- [generalization-campaigns-register.md](./generalization-campaigns-register.md) — Complete archive of pushed Campaigns 1–30 (exact SHAs, LOC deltas, shards, review results, Check A/B logs).
- [adversarial-reviews/c30-plan-vs-actual.md](./adversarial-reviews/c30-plan-vs-actual.md) — Campaign 30 3-slice independent plan-vs-actual adversarial review (`PASS` × 3).

---

## Verified Checkpoint Summary (Post-Campaign 30)

| Layer | Files | LOC | Notes |
|---|---:|---:|---|
| `impl/api/core/session` | 711 | 116,999 | Target `81,114` |
| `services/` | 22 | 2,462 | Max `415` LOC (`HydraWorkerMain.lean`) |
| `laws/proof/system-laws` | 294 | 79,702 | Target `42,497` |
| **Subtotal (`packages/` + `services/`)** | **1,027** | **199,163** | Below 200k; max `858` LOC (`HydraWebLocal/Http.lean`) |
| `docs/manual/` | 59 | 7,876 | Blueprint: `171` nodes, `11,204` local reader links, `2` honest open obligations |
| **TOTAL (`packages/` + `services/` + `docs/manual/`)** | **1,086** | **207,039** | **`0` files `> 1,000` LOC** |

### Campaign 30 reduction constraints
- Every shard and combined campaign MUST be strictly net-LOC-negative; **0** compatibility `abbrev`s, **0** `$legacy$`/`*Of` shims, **0** additive migrations.
- **0** new `[[require]]` edges in any `lakefile.toml` (only remove unused `[[require]]` edges).
- **0** patches to `lean-grpc` or `packaging/lean/dependencies.nix`; keep Option C 5-RPC `SnapshotUpload` wire protocol; keep `packaging/lean/interface.nix` intact; keep `HydraSqlApi` 100% JSON-free.
- **0** `.lean` files `> 1,000` LOC; **0** `sorry`/`axiom`/`unsafe`/tactic-`admit`/`native_decide`; never write unqualified `SELECT col::text ... ORDER BY col` in PostgreSQL.
- Preserve all DB role-fencing/immutability triggers, 4 pre-row advisory locks, shell fault-proxy SQL substrings, and protected safety suites (`GroupEvaluationBudget`, `PostgresHostGroup`, `TerminationEvidence`, `BatchAppend`, `GroupExpansion`, `RosterExpansion`, `HydraQueueSQLiteLaws/BuildIngress.lean`).
- Keep `hydra-examples` strictly read-only; coordinate changes with its owner.

---

## Historical Campaign 30 verification procedure

These commands record the historical environment. For a new checkout follow [AGENTS.md](../../AGENTS.md)
and [Verification](../manual/HydraDocs/Verification.lean). The old procedure does not authorize publication.

1. **Cold Lean checkout setup (from [AGENTS.md](../../AGENTS.md)):**
   ```bash
   mkdir -p .lake/tmp && export TMPDIR="$PWD/.lake/tmp"
   nix develop .#lean --command bash -c '
     set -euo pipefail
     hydra-prepare-lean
     mkdir -p .lake/cache/mathlib
     MATHLIB_CACHE_DIR="$PWD/.lake/cache/mathlib" lake exe cache get
   '
   ```
   *(Always use `nix develop .#lean --command bash -c '...'`, never `bash -lc`. For parallel worktrees, copy only `.lake/{build,packages,cache}` — never symlink into another build tree.)*

2. **Check A (isolation, imports, tests, fresh Blueprint):**
   ```bash
   mkdir -p .lake/tmp && export TMPDIR="$PWD/.lake/tmp"
   nix develop .#lean --command bash -c '
     set -euo pipefail
     python3 scripts/check-isolation.py
     lean -DwarningAsError=true --run packaging/LeanImports.lean --check
     if test -d _out/site/html-multi; then mv _out/site/html-multi "$(mktemp -d _out/site/previous.XXXXXX)/"; fi
     lake env lake exe vbp build
     lake exe vbp check --site _out/site/html-multi
     node scripts/check-blueprint-graph.cjs _out/site/html-multi
   '
   ```

3. **Check B (9 full Nix targets, `--max-jobs 1`):**
   ```bash
   mkdir -p .lake/tmp && export TMPDIR="$PWD/.lake/tmp"
   nix build --no-link --max-jobs 1 \
     .#checks.x86_64-linux.lean-laws \
     .#checks.x86_64-linux.cpu-policy \
     .#checks.x86_64-linux.cpu-arbitration \
     .#checks.x86_64-linux.hydra-lean-interface-client \
     .#hydra-design-manual \
     .#hydra-design-manual.tests.layout \
     .#hydra-lean-runtime.productionLibrary \
     .#hydra-scheduler-unwrapped \
     .#hydra-perl
   ```

4. **Historical gate:** independent plan-versus-actual reviews, repairs, checks A and B, a line-count audit
   and verification of the published tree against the reviewed tree.

---

## Historical Campaign 31 plan (4 Disjoint Parallel Worktrees `C31-A..D`)

**Projected net Δ:** `-560` to `-770` LOC across 4 disjoint shards; zero new `[[require]]` edges; zero compatibility `abbrev`s.

### `C31-A` — Unified `JournalJson` Raw-SQL Notification Store & Law (`Postgres` ↔ `SQLite`) + `HydraElasticityKubernetes` Closure Dedup
- **Files (8):**
  - `packages/storage/notifications/implementations/json/HydraNotificationsJson/Recovery.lean`
  - `packages/storage/notifications/implementations/postgres/HydraNotificationsPostgres/Postgres.lean`
  - `packages/storage/notifications/implementations/sqlite/HydraNotificationsSQLite/SQLite.lean`
  - `packages/storage/notifications/implementations/json-laws/HydraNotificationsJsonLaws/Recovery.lean`
  - `packages/storage/notifications/implementations/postgres-laws/HydraNotificationsPostgresLaws/Refinement.lean`
  - `packages/storage/notifications/implementations/sqlite-laws/HydraNotificationsSQLiteLaws/Recovery.lean`
  - `packages/control/elasticity/implementations/kubernetes/HydraElasticityKubernetes/WarmPool.lean`
  - `packages/control/elasticity/implementations/kubernetes-laws/HydraElasticityKubernetesLaws/WarmPool/Readiness.lean`
  *(Plus `sqlite-laws/lakefile.toml` only to drop newly unused `[[require]]` edges.)*
- **Changes:** Extract shared `encodeLiteral`, `decodeWriteResult`, `encodeTag`, and `storeOf` into `Hydra.Controller.Notifications.JournalJson` (reusing `encodeTag`/`decodeTag` shared with `HydraNotificationsJsonLaws/Recovery.lean`); prove `storeOf_refines` once in `HydraNotificationsJsonLaws/Recovery.lean`; delete duplicated Postgres/SQLite wrappers & proof boilerplate while preserving exact error messages, advisory locks, and SQL strings; factor `private def setWorker` out of `providerFor` in `WarmPool.lean` so `Readiness.lean`'s `provider_ok` stops copy-pasting the 24-line `IO` closure.
- **Verify:** `lake build @hydra-lib-notifications-json @hydra-lib-notifications-json-laws @hydra-lib-notifications-postgres @hydra-lib-notifications-postgres-laws @hydra-lib-notifications-sqlite @hydra-lib-notifications-sqlite-laws @hydra-lib-elasticity-kubernetes @hydra-lib-elasticity-kubernetes-laws HydraWebGatewayLaws.Jobsets.NotificationRecovery.Core`.

### `C31-B` — Fold `HydraFoundationProof/Distinct.lean` Into `HydraFoundation/Distinct.lean` + `Snapshot.lean` Dedup + Prune Dead `HydraFoundationProof` Surface
- **Files (14):**
  - `packages/foundation/core/HydraFoundation/Distinct.lean`
  - `git rm packages/foundation/proof/HydraFoundationProof/Distinct.lean` (`-215` LOC)
  - `packages/compute/placement/core/HydraPlacement/Snapshot.lean`
  - 7 importers: `RosterExpansion.lean`, `PostgresHostGroup.lean` (preserve all 8 safety theorems!), `WorkerLocality/Grouped.lean` (also drop unused `Std.Data.HashSet.Lemmas`), `Enrollment.lean`, `Visit.lean`, `Visit/Core.lean`, `SharedResult.lean`
  - `docs/manual/library-reuse-evidence.md`
  - `packages/foundation/proof/HydraFoundationProof/{Mutex,WP,WP/Core}.lean`
- **Changes:** Move live distinctness/`StrictSortedBy`/`CanonicalRoster` theorems into `HydraFoundation/Distinct.lean` (omitting dead `mem_distinctByGo`/`List.mem_distinct`); reuse `List.allDistinct_eq_true_iff_nodup` in `Snapshot.lean`; delete 6 zero-caller `Spec.stateRefT_*` in `Mutex.lean` (keep `Spec.atomicT_*`) and verified zero-caller non-`@[spec]` lemmas (`AtomicT.some_mapM_lift_EIO_ok`, `IO.FS.withFile_{ok,error}_iff`, `ST.Ref.modifyGet_IO_eq`, `Triple.exists_error_of`, `BaseIO.bind_mk_iff`, `BaseIO.Returns.pure_iff`).
- **Verify:** `lake build @hydra-lib-foundation @hydra-lib-foundation-proof @hydra-lib-placement @hydra-lib-elasticity-postgres-laws @hydra-lib-elasticity-scheduler-postgres-laws @hydra-lib-queue-nix-laws @hydra-lib-queue-postgres-laws @hydra-lib-queue-sqlite-laws @hydra-lib-web-laws-gateway`.

### `C31-C` — Worker/Server `ProvisionedScope` & `NixSelection` `Std.ExtTreeMap` Migration + Dead Shim/Section Cleanup
- **Files (13):**
  - `packages/compute/worker/implementations/nix-execution/HydraNixExecution/LaunchScope/{Preparation,Footprint,InputRetention/Managed}.lean`
  - `packages/compute/worker/implementations/nix-execution/HydraNixExecution/ManagedWarm/Config.lean`
  - `packages/compute/worker/implementations/nix-execution-recovery/HydraNixExecutionRecovery/LedgerBootstrap.lean`
  - `packages/compute/worker/implementations/nix-execution-laws/HydraNixExecutionLaws/Authority/Protocol/NamedAuthority/Staging.lean`
  - `packages/compute/worker/implementations/server/HydraWorkerServer/Runtime/{Server,Entry}.lean`
  - `packages/control/system-laws/HydraSystemLaws/Queue/Planning/WorkerLocality/Alignment.lean`
  - `services/managed-warm-issuer-postgres/HydraManagedWarmIssuerPostgresMain.lean`
  - `lean-tests/gateways/WorkerFootprint.lean` (only if updating `binaryCacheSelector` qualifier)
  - `packages/compute/planning/laws/HydraPlanningLaws/Forecast/Locality/Coverage.lean`
  - `packages/storage/completion/implementations/postgres-laws/HydraCompletionPostgresLaws/Promotion.lean`
- **Changes:** Migrate `scopes`/`profiles` from `Std.HashMap` to `Std.ExtTreeMap`; drop `Preparation.binaryCacheSelector` abbrev shim; delete dead `section Minimum` (`Observation`) in `Coverage.lean` and dead `FenceAttestation.matchesPlan_iff` in `Promotion.lean`.
- **Verify:** `lake build @hydra-lib-worker-nix @hydra-lib-worker-nix-recovery @hydra-lib-worker-nix-laws @hydra-lib-worker-server @hydra-lib-planning-laws @hydra-lib-completion-postgres-laws @hydra-managed-warm-issuer-postgres HydraSystemLaws.Queue.Planning.WorkerLocality.Alignment` + typecheck `lean-tests/gateways/WorkerFootprint.lean`.

### `C31-D` — Web Gateway, `IetsInventoryJournal/Reader`, `IetsRun`, & `HydraNix` `Std.ExtTreeMap`/`ExtTreeSet` Sweep + Web `HydraSystemLaws` Compression
- **Files (17):**
  - `packages/gateways/web/implementations/gateway/HydraWeb/Jobsets/NamedPublication.lean`
  - `packages/gateways/web/implementations/gateway/HydraWeb/Runtime/NamedPublication.lean`
  - `packages/gateways/web/implementations/gateway-laws/HydraWebGatewayLaws/Jobsets/NamedPublication.lean`
  - `packages/gateways/web/implementations/gateway/HydraWeb/Jobsets/Remote/{Journal,Scheduled,Service,Catalog}.lean`
  - `packages/gateways/web/implementations/gateway/HydraWeb/Jobsets/{NativeWorker,Sharded}.lean`
  - `packages/compute/evaluation/core-journal/HydraEvaluation/IetsInventoryJournal/Reader.lean`
  - `packages/control/registry/implementations/shard-sqlite/HydraRegistryShardSQLite/{Delegation,IetsCoverage,IetsRun}.lean`
  - `packages/substrates/nix/implementations/cli/HydraNix/{Iets,NixActivities}.lean`
  - `packages/control/system-laws/HydraSystemLaws/Web/Jobsets/{NamedPublication/History,PublicationReads}.lean`
  *(Plus any `lean-tests/gateways/*.lean` type annotations if found.)*
- **Changes:** Migrate `AckPaths`, `accounting`/`accounts`, `byPath`, `children`, `Assignments`, `names`, `scopes`/`inventories`/`seen`/`satisfied`/`facts`/`positivePaths`, and `HydraNix` maps/sets to `Std.ExtTreeMap`/`ExtTreeSet` (keeping `distinctKeys` in `Delegation.lean` unchanged so `ShardAuthority/SQLite.lean` stays untouched; `Ord`/`TransOrd`/`LawfulEqOrd (List String)` are built in to `Std.Data.ExtTreeMap`); compress `NamedPublication/History.lean` (`556` LOC) & `PublicationReads.lean` (`327` LOC).
- **Verify:** `lake build @hydra-lib-web @hydra-lib-web-laws-gateway @hydra-lib-evaluation @hydra-lib-registry-shard-sqlite @hydra-lib-registry-shard-sqlite-laws @hydra-lib-nix HydraSystemLaws.Web.Jobsets.NamedPublication.History HydraSystemLaws.Web.Jobsets.PublicationReads`.

---

## Historical Campaign 32+ proposals

1. **`HydraIngestion/Ingestion.lean` `ReportTable` + downstream law files:** Migrate `reports` from `Std.HashMap` to `Std.ExtTreeMap (List String) _ compare`.
2. **`ReportMaterialization` `registerRows` / `registerRowsBatch` unification:** Deduplicate sequential/batch registration paths and proof surface in `HydraQueue/ReportMaterialization/Core.lean` and `HydraQueue*Laws`.
3. **Remaining `Std.HashMap`/`Std.HashSet` sweep:** `HydraEvaluationShards/ParallelEvaluation.lean`, `HydraEvaluationNixCache/DerivationPublication.lean`, `HydraPlacementApi/Snapshot/Basic.lean`, `HydraPlacement/CommonDimensions.lean`, `HydraPlanning/PhaseTelemetry/Projection.lean`, `HydraPlanning/RecordingForecast*.lean`, `HydraWorkerRpc/Grpc/Footprint/Group.lean`, `HydraAdmission/*`, `HydraDeliveryFiles/*`, `HydraDirectoryScheduler/*`, `HydraElasticityFiles/*`, `HydraQueueNix/*`, `HydraQueuePostgres/*`, `HydraQueueSQLite/ProposalFile.lean`, `HydraRegistryRpc/*`, `HydraRegistryStorage/*`, `HydraDirect/*`, `HydraWebLocal/{Definition,Parity}.lean`, `HydraCompletionSQLite/ResourceReserved.lean`, `HydraNix/Direct.lean`, `HydraSqlApi/KeyedPool.lean`, `HydraSchedulerMain.lean`.
4. **Structural Wave 0–4 reductions toward `132,761` LOC:** Large-file proof and implementation compression across `HydraSystemLaws` (`14,731` LOC), `HydraQueuePostgres`, `HydraWeb`, `HydraEvaluationLaws`, `HydraWebGatewayLaws`, `HydraRegistryLaws`, `HydraQueueLaws`, `HydraCompletionPostgres`, `HydraTransportLaws`, `HydraQueueSQLiteLaws`, and `HydraFoundationProof` (`WP`/`Mutex`).
5. **Open architectural decisions from [carbon-denotational-derivation-audit.md](./carbon-denotational-derivation-audit.md):**
   - Authorize relaxing `LeanImports.lean`/`prebuilt.nix`/`check-isolation.py` for runtime `Aesop`/`Cli`/`Qq` and Blueprint claim consolidation (`416 → 165` claims).
   - `SnapshotUpload` 5-RPC retirement toggle (`-1,880` LOC) vs retaining sub-256 KiB proxy chunking.
   - FFI-only vs subprocess SQL test wrappers.

### Technical Notes Worth Remembering
- Import the full `Std.Data.ExtTreeMap` umbrella (not `.Basic`) to get built-in `UInt64.instOrd`, `UInt64.instTransOrd`, `UInt64.instLawfulEqOrd`, `Std.instTransOrdProd`, `Std.instLawfulEqOrdProd`, and `List String` `Ord`/`TransOrd`/`LawfulEqOrd`. Only a 1-line `private local instance {α β} [Ord α] [Ord β] : Ord (α × β) := lexOrd` is needed for product keys.
- `ReservationGrantTrace.lean`: keep `private opaque representation`; Lean 4's `constructor` tactic bypasses `private mk ::` without `import all`, breaking `lean-tests/control/SQLiteProposalRetirement.lean:26`.
