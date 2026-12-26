import HydraEvaluationLaws.ReportReordering
import HydraQueueSQLiteLaws.NamedEvaluationMaterialization.History
import HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Recovery
import HydraSystemLaws.Queue.NamedEvaluationMaterialization.Recovery
import HydraStoreNixLaws.Retention
import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Remote evaluators" =>
%%%
tag := "remote-evaluator-deployment"
%%%

{ref "queue-recovery-deployment"}[Guarded recovery] requires {ref "journal-provisioning"}[journal provisioning]. Separate stores need derivation transfer between {ref "producer-cache-deployment"}[publisher] and {ref "named-authority-deployment"}[worker].

# Evaluation worker app

`nix run .#hydra-evaluator-worker -- ./evaluator.json` starts native gRPC over h2c for a trusted controller. Optional IPv4 `HOST:PORT` overrides `127.0.0.1:50060`.

:::table +header
* * Input
  * Binding
* * `evaluator.json`
  * Choose a local SQLite `journal` path or a shared `postgresJournal`. Supply `profiles` with `key`, `source` and `evaluationArgs`. Database access uses in-process `libsqlite3` (`HydraSqlSQLiteFfi`) and `libpq` (`HydraSqlPostgresFfi`) pools; the launcher bundles Iets.
* * Controller
  * Start with profile key and attempt. Read committed pages by attempt and ordinal.
* * Direct producer
  * `evaluationArgs` followed by `source`. Match arguments to executable. Allow instantiation for worker derivations.
:::

Iets is the default and supports controlled contexts and branch inventories. For deterministic parallel evaluation reports, pass `--deterministic-reports` (and optionally `--stats-file PATH`) to `hydra-iets eval-jobs` and set `"deterministicReports": true` in the profile's `bindingDescriptor`. Deterministic mode strips volatile `stats` (`wallMs`, `allocBytes`) from the journal stream into `--stats-file` (as `{"attrPath":...,"stats":...}` JSONL) and streams lexicographic `attrPath` prefix reports in real time so mid-evaluation crash and failover tests continue to observe open prefixes before later attributes finish. Omitting `--deterministic-reports` preserves legacy unsorted streaming with inline `stats` unchanged. For direct `nix-eval-jobs` on the evaluator host, run `nix build .#nix-eval-jobs --out-link ./pinned-evaluator` and retain the root. Use `realpath ./pinned-evaluator/bin/nix-eval-jobs` for both worker `bindingDescriptor` (`{"nixEvalJobs":"/absolute/path/to/nix-eval-jobs"}`) and gateway `remote.profiles[].nixEvalJobs`.

The controller checks the recorded profile, source, arguments and executable against its expected binding. A change of Nixpkgs can give the same Iets release a different store path. Keep the previous executable and profile for pending starts, and update both ends before starting new attempts. Preserve inputs and evaluation environment. Exact replay observes the attempt without launching. Restart reopens committed pages. Replacing an abandoned producer requires a new authorized attempt.

The two-guest `evaluator-start` VM checks independent protobuf starts and replay, changed or unknown profile refusal, open Iets reads and exact page recovery after restart. The evaluator uses its daemon. Reports carry observations. Workers obtain derivations and inputs through stores.

## Supervise a managed evaluation

{bpref "detached-managed-evaluator-capture"}[Managed evaluation] applies to single producers.

* Linux systemd with transient service privileges. Private persistent `managedIets.directory`, trusted executable and access to the configured journal from the transient service. Override bundled `systemd-run` with absolute `managedIets.systemdRun` if necessary.
* Worker `bindingDescriptor` set to `{"managedExecution":"systemd-cgroup-v2"}`. Gateway `remote.profiles` entry with `managedExecution: true`.
* SQLite evaluator quota on an unused registry or the {ref "named-queue-deployment"}[named queue].

Prepare sources before admission or configure {ref "evaluator-input-staging-deployment"}[staging]. The launcher disables import-from-derivation and uses the local Nix daemon. Private networking and cgroup supervision cover the local evaluator tree. Account for daemon use, remote execution and host loss separately. The {bpref "detached-managed-evaluator-capture"}[capture owner] survives gRPC replacement. Losing it after begin can leave an open attempt charged.

The `managedIets` settings configure supervision for both Iets and `nix-eval-jobs`. Keep the default Iets executable configured. To select `nix-eval-jobs`, set `bindingDescriptor.nixEvalJobs` to its absolute path in the evaluator profile. Match source and arguments to the jobset.

```
{
  "key": "main-alternate",
  "source": "/srv/hydra/jobs.nix",
  "evaluationArgs": ["--workers", "1"],
  "bindingDescriptor": {
    "managedExecution": "systemd-cgroup-v2",
    "nixEvalJobs": "/absolute/path/to/nix-eval-jobs"
  }
}
```

Set the matching gateway entry in `remote.profiles`.

```
{
  "project": "example", "jobset": "main", "profile": "main-alternate",
  "managedExecution": true, "nixEvalJobs": "/absolute/path/to/nix-eval-jobs"
}
```

The helper supplies `eval-jobs` only to Iets. Both producers receive configured arguments, `--eval-store daemon --option allow-import-from-derivation false --max-jobs 0` and source. Omit `--`. Allow instantiation for staging.

Before changing producer, finish pending commands and captures with original helpers. Upgrade gateway, evaluator and detached helpers together for the new handoff format. Preserve original profile, executable and journal for outstanding starts and retries. Moving to managed admission requires a fresh registry. Include scheduled profiles in {ref "named-queue-deployment"}[selection rules] before first use.

## Staging an evaluator source
%%%
tag := "evaluator-input-staging-deployment"
%%%

{bpref "durable-jobset-evaluator-adapter"}[Single-producer staging] copies a Nix source closure before launch. Drain old launches and upgrade every participating gateway, listener and helper first. Older Iets listeners can accept the descriptor without staging.

Match jobset source and profile `source` exactly at `/nix/store/<hash>-<name>`. Use ASCII letters, digits and `+-._?=` only. Quote `?` in shell paths. Exclude subpaths, flake references and branch inventories.

On the trusted origin set `source` to the path and `store` to the origin selector. Extract NAR identity before publishing the closure.

```
nix --store "$store" path-info --recursive --json --json-format 2 -- "$source" |
  jq -e --arg root "${source##*/}" '.info[$root] | select(.) | {narHash, narSize}'
```

Copy the SHA-256 SRI and positive byte count object alongside provider and execution settings in gateway `remote.profiles[].inputArtifact` and worker `profiles[].bindingDescriptor.inputArtifact`. Direct and managed Iets and `nix-eval-jobs` support staging. Assign changed sources new profile keys. Preserve outstanding bindings.

Add one `inputStaging` entry per staged profile in `evaluator.json`. Supply absolute trusted tool paths and configure Nix to trust cache signatures. Trust reference metadata separately.

```
"inputStaging": [{
  "profile": "main-alternate",
  "nix": "/run/current-system/sw/bin/nix",
  "nixStore": "/run/current-system/sw/bin/nix-store",
  "cache": "https://inputs.example.org"
}]
```

:::table +header
* * Start
  * Transfer
* * Fresh
  * Require attributed profile binding and operation token. Check the cache even on a daemon hit. Verify the destination closure against that observation.
* * Recorded refusal
  * No producer launch. Partial inputs can remain. Repair the cache and submit a new trigger.
* * Exact replay
  * Read the original attempt without another transfer.
:::

Keep the cache available through staging. Retain the daemon’s copy through evaluation. Provision inputs outside the closure separately.

## Provisioning a protected evaluator journal
%%%
tag := "journal-provisioning"
%%%

Provision {bpref "durable-jobset-evaluator-adapter"}[journal identity] before guarded recovery, publication repair or managed telemetry. Supply `profiles`. For SQLite use an unused absolute `journal` path in a protected directory. For PostgreSQL use the shared service settings below. Initially omit `prelaunchAuthority`.

```
nix run .#hydra-evaluator-worker -- --provision-journal ./evaluator.json
```

Save the printed journal identity (`hydra-journal-v1:` and 64 lowercase hex digits) as `evaluator.json` field `prelaunchAuthority`. Match evaluator authority in registrations, routes and selection rules. On the matching `evaluators` entry in `queue.json` set `authority` to this identity and `enablePrelaunch` to `true`. Start normally.

The `prelaunchAuthority` field pins the journal for `StartAtAuthority`, `Prelaunch`, qualified page and chunk reads, and publication repair. The {bpref "headless-named-evaluation-consumer"}[protected route] never falls back to legacy calls on mismatch or old peers. Legacy reads lack recovery identity evidence. Ordinary `Start` requires a separate unprotected listener. SQLite can run without protection. PostgreSQL requires it.

Restrict access to trusted controllers. Identity cannot authenticate callers. Prelaunch can seal matching profiles without presenting scheduler grants. Fence old writers and preserve one history across moves. Stale backups carry the same identity.

Provisioning refuses existing journals. Inspect remnants of failed provisioning. Route new work to a fresh journal and keep outstanding attempts on their original deployment. Protected restart requires the matching journal and identity. Ordinary mode rejects provisioned journals. Reopening restores observations without restarting permitted producers.

### Share a PostgreSQL journal across evaluator peers

Use the {bpref "durable-jobset-evaluator-adapter"}[protected PostgreSQL journal] with an exclusive database schema and the same service name and absolute service file path on every peer. Omit both `journal` and `sqlite`. PostgreSQL transactions execute in-process via pooled `libpq` (`HydraSqlPostgresFfi`) connections configured through the service file.

```
{
  "postgresJournal": {
    "service": "hydra-evaluator",
    "serviceFile": "/run/secrets/evaluator.conf",
    "epoch": 0
  },
  "reportAdmissionBytes": 1048576,
  "profiles": [{"key": "main", "source": "/srv/hydra/jobs.nix", "evaluationArgs": []}]
}
```

For replicas use `hydra-evaluator-worker --serve-postgres CONFIG HOST:PORT`. This command rejects SQLite configuration before opening a local journal. The ordinary positional command continues to accept either backend.

For planned single-listener scale-down on a shared PostgreSQL journal without stopping the evaluation authority, assign each listener incarnation a fresh unique identifier via `listenerInstance` in `evaluator.json` or `HYDRA_EVALUATOR_INSTANCE` (1–128 printable ASCII characters excluding whitespace and `:`, never reused across process restarts; otherwise a fresh random `listener-<hex>` ID is generated at startup). Operators inspect or retire one listener instance via:

* `hydra-evaluator-worker --inspect-listener CONFIG HOST:PORT [--expected-instance ID]` — read-only gRPC check returning `status` (`"serving"`, `"draining"`, or `"drained"`), `authority`, `epoch`, `listenerInstance`, `draining`, `quiescent`, `safeToRemove`, `pendingStarts`, `activeProducers`, `activeAttempts`, and `drainReceipt`.
* `hydra-evaluator-worker --drain-listener CONFIG HOST:PORT [--expected-instance ID] [--wait-ms MS]` — atomically fences all new `Start`/`StartAtAuthority` requests on that listener instance (including requests on already-open HTTP/2 connections) while accounting for any Start racing the fence and waiting for active in-process local producers to finish. Refuses mismatched `authority`, `epoch`, or `--expected-instance` before mutating the fence, so stale drain calls cannot fence a replacement listener. Exits `0` with `drainReceipt` (`listener-drained-v1:<authority>:<epochOrLocal>:<listenerInstance>`) iff `safeToRemove` is `true`; otherwise prints the draining JSON state and exits `1` so the caller waits for completion. Peer listeners continue serving Starts, reads, and replays normally. `safeToRemove` covers only in-process local producers hosted by this listener; detached managed producers and host termination are tracked separately.

Reconciling an interrupted evaluation (`Reconcile.visitGroup`) resumes both post-resolution hold release and post-release child delivery for ordinary assignment-0 and transferred assignment-1 winners without restarting the producer (`Start`). Cancelled, abandoned, and failed evaluations release any remaining terminal hold without contacting the producer or delivering a child. For multi-page sealed journals, `visitGroup` and `ManagedWarm.nextPageBatched` continue draining pages until `Position.exhausted` (`terminal.any (fun m => next == m.reportCount)`) rather than stopping on `terminal.isSome`, and handle marker-only boundary seals (for example at page boundaries such as `0` or `128`) by committing the empty terminal marker after checking inventory emptiness. Already-consumed prefixes stay stable across retries with zero duplicate `Start` calls.

Protect the libpq service file, credentials and network route. Point the service at one writable history. Provision once at epoch zero and distribute the returned `prelaunchAuthority` before starting listeners. Keep `reportAdmissionBytes` identical to provisioning, including omission. After an ambiguous provisioning reply have the database administrator verify the writer and inspect the UTF-8 identity bytes in `hydra_evaluation_journal.authority` before publishing the identity. Repeating provisioning cannot adopt an existing schema. For grouped `hydra-managed-warm-setup-postgres` installations, precommitted intents are written immutably to `hydra_installation_intent.precommitted` (on `managed` first, then `source` and `ledger`) before provisioning tables, pinning each database's `(db, system_identifier, pg_database.oid)` identity (`DbIdentity` alongside top-level `srcOid`, `ledOid`, and `manOid`) so redirected databases and uncommitted same-name `createdb` replacements are rejected before writes while physical streaming-replication failover preserves `(db, sysId, oid)`, and committed receipts are persisted immutably in `hydra_resource_reserved.installation_receipts` before stdout. Recover committed receipts read-only via `--recover-receipt CONFIG [--verify-journal]` or `--recover-attach-receipt CONFIG [--verify-journal]`; committed receipt recovery and logical backup restore run before precommit checks and remain independent of `oid`. When setup or `--attach-group` is interrupted before receipt persistence, inspect state read-only with `--inspect-installation CONFIG [--verify-journal]` or `--inspect-attach-installation CONFIG [--verify-journal]` (`committed`, `interrupted_precommit`, or `uninitialized`) and resume idempotently with `--continue-setup CONFIG [--verify-journal]` or `--continue-attach-group CONFIG [--verify-journal]`. Legacy precommitted intents that lack `srcOid`, `ledOid`, or `manOid` require that database to already carry a matching `hydra_installation_intent.precommitted` row and refuse uninitialized targets before writes. Passing `--verify-journal` checks the live gRPC evaluator journal authority at `host:port` predictively during `--inspect-*` and `--continue-*` as well as on receipt recovery. Continuing `installGroup` installs `report_policy_history` and its `retain_policy_history` trigger idempotently, and `verifiedGroup` requires both the trigger and destination `group_migrations` table. Both `--inspect-installation` and `--continue-setup` refuse leased controlled intake before writing because `controllerTerm` is not persisted in precommitted intent. A partially provisioned database without a matching precommitted intent or receipt is refused and must not be adopted.

On the gateway HTTP interface, `POST /api/v1/jobsets/<project>/<jobset>/trigger/lookup` accepts `{"triggerId": "...", "force": true|false}` (with optional `force` and rejecting unknown fields, `epoch`, or `runId`), never allocates a run, checks `force` agreement (`409 trigger_conflict` on mismatch), and returns `200 OK` with `{accepted, durable, replayed, runId, epoch}` or `404 unknown_trigger`. For abandoned assignment-0 evaluations disposed via `--dispose-abandoned-evaluation`, `hydra_resource_reserved.abandoned_evaluations` is authoritative and transitions `recoverable_requests.state` to `'cancelled'` (never archive-eligible `'succeeded'`); gateway run reads report `failed` with any existing realized child visible whether the original evaluator journal is offline, online-unsealed, or receives a delayed terminal seal.

Reserve schema ownership and epoch updates for administrators. Give trusted adapter writers schema usage, function execution, reads on all three tables, inserts on `attempts` and `reports`, and updates on `attempts`. PostgreSQL also needs `UPDATE (singleton)` on `authority` for the shared row lock. Grant only that update column to writers. Keep credentials away from untrusted SQL clients.

After independently fencing any old primary and preserving every acknowledged commit, run the following command with administrative credentials and the current configuration.

```
nix run .#hydra-evaluator-worker -- --advance-journal-epoch ./evaluator.json
```

Set `postgresJournal.epoch` to the returned number on each peer and restart. After a lost reply check the stored epoch before proceeding. Reads already in progress may finish on their earlier snapshot. New operations from stale handles fail. A writable copy can retain the same identity and epoch. The database guard cannot fence that copy or stop a running evaluator process. An abandoned Begin still needs authorized replacement. Changing the epoch does not grant permission to rerun it.

When provisioning fresh scheduled work with `hydra-managed-warm-setup-postgres`, use `evaluationResourceLimits` for the evaluator pool and `evaluationPlacement.demand` for each grant. Omitting the limits keeps a one-CPU pool and requires a demand of one CPU. To permit two overlapping grants, for example, set the limits to `[{"name":"cpu","maximum":2}]` and the demand to `[{"name":"cpu","units":1}]`. Preserve the returned evaluator limits on every reader and writer. The managed realization pool is independent.

For shared evaluation capacity across multiple independent jobsets, configure the opt-in durable `evaluationGroupBudget` on fresh `setup` and attach additional lanes with `--attach-group`. Each enrolled lane keeps its own evaluator ledger history, distinct evaluation origin, and disjoint invocation range while drawing from one pool-wide resource bound and optional `maxPerLane` fairness cap; enrolling additional lanes never changes the policy limits or existing holds. Atomic takeover exchanges (`beginSwap` followed by the local single-transaction exchange and `completeSwap`, or `cancelSwap` on abort) mark the successor with `swappingFrom = some predOp` and charge `max(demand(predecessor), demand(successor))` once across the active pair so replacement can proceed even at full saturation without exceeding the bound. During crashes and retries, active holds maintain the monotone bracket invariant `group_held ≥ local_held`, preventing double-charging on exact replay. Operators inspect pool usage, remaining capacity, per-lane holds, and staged swaps read-only with `--inspect-group-evaluation-budget`. Omitting `evaluationGroupBudget` preserves existing per-ledger evaluator histories unchanged.

Explicit successor authorization requires a different protected journal and enough spare capacity in every charged dimension. The predecessor may still be running and keeps its full charge. Other work can consume that capacity first. A larger limit grants no permission to start a replacement.

For {bpref "managed-warm-selection-recovery"}[grouped prefix recovery], keep the original grouped roster configuration intact. In a separate protected copy add only `managedSuccessor`, using the same authority, endpoint and concurrency fields as for one placement. Keep the full ordered worker rule. Run `--install-managed-successors CONFIG` once on the evaluator ledger. Use `--reserve-managed-successors CONFIG REQUESTS` for explicit authorization and `--visit-managed-successors CONFIG REQUESTS` for the corresponding visit manifest. After losing the manifest, use `--resume-grouped-successor CONFIG TRIGGER` with the exact registered token. A missing transfer prints `missing`, a short open prefix prints `deferred` and agreement prints `matched`. Inactive, inconsistent and unconfirmed visits fail. For explicit continuation, install the selection table with `--install-managed-successor-selection CONFIG`. Use `--select-grouped-successor CONFIG TRIGGER` to accept the replacement’s report and `--repair-grouped-successor CONFIG TRIGGER` to recover the accepted child, including offline. The {bpref "managed-warm-selection-recovery"}[operator commands] use the same protected receipt and registered token.

For a fresh {bpref "managed-warm-selection-recovery"}[grouped roster with automatic delivery] (accepting `1 ≤ placements.size` uniformly for single-worker and multi-worker fleets), install the transfer table and run `--install-managed-successor-selection CONFIG` on the operator copy. Make a separate polling copy and add `"managedSuccessorPolicy": { "repair": true, "autoSelect": true, "autoSettle": false }`. Use this copy for `--install-roster`, `--visit-roster` and `--poll-roster` only. An existing version-one cursor cannot be reused or reset by this installation. Preserve the replacement authority and use the operator copy for explicit reservations against that same authority. A coordinator can then resume delivery without the reservation file. Listener failure alone never authorizes a replacement.

During concurrent evaluation and reconciliation, `hydra-web-gateway` serves historical run reads (`GET /api/v1/jobsets/<project>/<jobset>/runs/<epoch>/<id>`) through `ScheduledObservation.observeGroupLive` and `Successor.Observation.inspectLive`. Producer transfer retains `proposal_enrollment` before clearing `pending`, and the live observers treat in-flight transfers as provisional while verifying committed tickets and classifications. On backend failure, gateway stderr logs safe structured diagnostics distinguishing `kind=service_exception` from `kind=correlation_rejected reason=...` with run coordinates (`project`, `jobset`, `epoch`, `id`) and byte lengths, never credentials, tokens, payloads, or raw SQL. Historical run reads never infer terminal evaluation success from a completed child build alone: when evaluator journal endpoints are unreachable during a historical run GET, evaluations already settled in the evaluator ledger still return terminal status (`Evaluator journal offline; terminal status read from evaluator ledger`), while still-charged/unsettled evaluations report `pending` (`Cannot read evaluator journal:...`) until an authoritative journal endpoint is reachable.

For high-availability PostgreSQL promotion, `hydra-registry-replay` and `hydra-postgres-promote --watch --auto-promote --fence-command CMD` refuse promotion whenever `replay_lsn < receive_lsn` or `replay_lsn != receive_lsn` (including an incomplete multi-page WAL record at a crash boundary) or when the fence command exits non-zero or returns invalid fence evidence. Dynamic epoch discovery reads the committed route authority via `Hydra.Agent.RecoveryPostgres.Routing.discoverPromotionRequest?`. Never bypass this guard or force promotion past an unverified WAL tail; recover by restarting the original writer to finish or abort the incomplete record on the same timeline, or by waiting for an authoritative complete timeline. The consolidated `hydra-check-suite` executable dispatches the VM verifier subcommands (`completion-history`, `evaluator-journal`, `evaluator-registration`, `nixpkgs-release-journal`, `reserved-grants`, `scheduler-composition`, `worker-admission`, `kubernetes-builder`, and `managed-nix-evidence`).

`registration-v2` and `scheduled-trigger-group-v2` establish a fresh-history installation boundary for grouped evaluator reconciliation: pre-`registration-v2` bound histories (`registration-v1` or `managedSuccessorPolling`) fail closed read-only (`missing bound scheduler roster`) without mutating saved scopes, grants, or cursors. On an existing `registration-v1` stream with a no-ticket assignment-1 successor transfer (`missing selected output` or changed prefix without a matching job), retire assignment 0 via `--retire-grouped-predecessor` after verifying quiescence or external termination, never manufacture a synthetic `successor_selection` ticket or mutate ledger/journal rows or stream names, drain delivered realizations, and treat the retained assignment-1 hold as consumed evaluator capacity (adding `evaluationResourceLimits` headroom if needed while draining) until retiring the history for a fresh `registration-v2` installation, where no-ticket terminal non-deliveries settle natively. Pre-`Start` report lookup deferral preserves `pending` (exit `0`) when a reachable evaluator reports `.unknownAttempt` at frontier `0` with no checkpointed reports or terminal marker behind an earlier held window.

Control old producer access separately. Advancing the old PostgreSQL journal epoch fences new operations through stale handles. It cannot retract an in-flight read or Start, stop existing processes or revoke credentials for another listener using the current epoch. Keep both grants charged until settlement is independently justified.

Direct and detached managed capture support this journal. Detached capture can {ref "producer-cache-deployment"}[publish selected derivations before append]. Input quotes, managed telemetry and publication repair require SQLite. The local `PostgresEvaluator.lean` fixture races two listeners, reads an open report and its seal across both, and retires the old epoch. Hosted database failover and physical fencing remain deployment obligations.

## Recording managed evaluation phases
%%%
tag := "managed-evaluation-telemetry"
%%%

Optional `managedIets.telemetry` samples one profile on Linux systemd with cgroup v2. Prepare the source and private writable journal, state and telemetry directories. Example `evaluator.json` uses NixOS paths.

```
{
  "journal": "/var/lib/hydra-evaluator/journal.sqlite",
  "profiles": [{
    "key": "main",
    "source": "/srv/hydra/jobs.nix",
    "evaluationArgs": ["--workers", "1"],
    "bindingDescriptor": {"managedExecution":"systemd-cgroup-v2"}
  }],
  "managedIets": {
    "directory": "/var/lib/hydra-evaluator/managed",
    "telemetry": {
      "profile": "main",
      "directory": "/var/lib/hydra-evaluator/measurements",
      "systemctl": "/run/current-system/sw/bin/systemctl",
      "cgroupRoot": "/sys/fs/cgroup",
      "worker": "worker-a",
      "workKey": "ci-evaluation",
      "intervalMs": 500,
      "intervals": 64
    }
  }
}
```

{ref "journal-provisioning"}[Provision] and set `prelaunchAuthority` before `nix run .#hydra-evaluator-worker -- ./evaluator.json`. Match controller authority. Preserve existing protected identities and journals.

:::table +header
* * Telemetry
  * Requirements
* * Configuration
  * All fields required. Unique managed profile key, scheduler worker name, work key for comparable evaluations. `intervalMs` 1–60000 and `intervals` 1–65536.
* * Paths
  * Absolute evaluator paths. Local state and recording directories must support hard links. Missing recording directory can lose samples while evaluation proceeds.
* * Detached service
  * Same system manager and cgroup mount. Stalled queries delay service exit. Supply a trusted timeout wrapper for `systemctl` if needed.
* * {bpref "queue-recording-forecast"}[Observer]
  * Attach after reported spawn on fresh start. Check systemd invocation ID and cgroup path around each reading. Record elapsed intervals, CPU and sampled charged memory for helper and descendants.
* * Exclusions
  * Separate daemon, capture service and runnable demand. Handoff supplies settings outside the journal binding. Listener restart and Start replay cannot recover samples.
:::

`<command-nonce>.json` requires a complete interval and never overwrites prior data. Short runs, delayed spawn markers, lost attachment or failed writes can leave no file.

* Read `unit` and native `profile` with `offsetUsec` from the helper’s post-spawn timestamp to first successful reading.
* `stopped` records `sampleLimit`, `sourceUnavailable` or `clockStalled`. Capture end can cancel sampling. Check completion and capacity release against journal and execution authority.

Preserve `postSpawn` for {ref "aligned-recordings-deployment"}[forecasting]. A bare profile shifts the first interval to the planning origin. Collection leaves queue forecasts unchanged.

## Publishing derivations from a managed evaluator
%%%
tag := "producer-cache-deployment"
%%%

Optional top-level `derivationPublication` alongside `managedIets` stages derivations from the evaluator daemon for separate worker stores. This `evaluator.json` fragment selects `ci.job` declaring `out` under `main`.

```
"derivationPublication": {
  "nix": "/run/current-system/sw/bin/nix",
  "originStore": "daemon",
  "storeDir": "/nix/store",
  "cacheDirectory": "/var/lib/hydra/cache",
  "secretKey": "/var/lib/hydra/keys/ci.sec",
  "signer": "ci",
  "profile": "main",
  "selections": [{"name":["ci","job"],"output":"out"}],
  "timeoutMs": 30000
}
```

Use absolute Nix, a protected local cache and signing key outside the served tree. Set `signer` to the key name. Configure trust on both hosts and serve at `launchScopes[].derivationCache`. A signer name alone cannot authenticate metadata.

* SQLite uses {bpref "producer-publication-before-append"}[publication after confirmation]. A confirmed append or exact replay of a selected positive can trigger export. Failure logs and capture continues. A lost append reply can skip export even though the report committed. Leave `publishBeforeAppend` off.
* PostgreSQL requires both `derivationPublication` and top-level `"publishBeforeAppend": true` for {bpref "producer-publication-before-append"}[publication before append]. Omit both to disable export. The detached owner checks the selected positive against the derivation and verifies the signed copy before offering that report. Diagnostics and other names pass through. A failed export leaves the attempt open at the earlier prefix. Repeating Start for the same binding returns the existing attempt without retrying export. A conflict or epoch change can leave a signed copy with no accepted report.

Use protected host settings for `originStore`, Nix and the signing key. For replacement after producer loss, put `cacheDirectory` on independent persistent storage and preserve access to the same cache through the replacement route. Retain every needed closure through transfer. Verify signatures and contents at the receiver. A signed copy alone grants no launch permission and says nothing about build output availability.

The detached owner receives policy at handoff. Journal identity and source binding do not enforce policy. Coordinate all writers, drain old owners and check earlier reports separately before relying on coverage. Direct writes bypass this check. Set a positive `timeoutMs` in milliseconds. This bounds Nix polling per report. Export can delay discovery and leave partial copies.

## Repairing a missed export

Run {bpref "producer-publication-before-append"}[repair] on the evaluator with original {ref "journal-provisioning"}[protected journal], managed profile, executable, inputs, `managedIets` and `derivationPublication`. Extract the citation with `jq` from retained intent evidence in `intent.json`.

```
jq '.headlessReport | {authority, invocation, attempt, ordinal, binding, name, output, derivation, outputs}' intent.json > citation.json
nix run .#hydra-evaluator-worker -- --repair-publication ./evaluator.json ./citation.json
```

:::table +header
* * Citation fields
  * Exact representation
* * `authority`, `output`, `derivation`
  * Preserve the cited producer identity, output name and derivation path.
* * `invocation`, `attempt`, `ordinal`
  * Canonical decimal strings. Ordinals start at zero.
* * `binding`
  * Lowercase hexadecimal including the 32-byte operation token.
* * `name` and `outputs`
  * Literal segments and complete ordered name/path pairs including `null` paths.
:::

Use exactly the extracted fields. Exclude scheduler operation, assignment and store selector.

Repair checks the cited positive in an open or sealed journal against one matching managed profile. It exports once under current policy and verifies even warm caches. Retry the same citation after failure or lost reply. Restore missing origin or damaged cache separately. The check covers this transfer alone. It creates no grant or producer.

Enable `"repairPublicationOnStartup": true` in `evaluator.json` with provisioned `prelaunchAuthority` and managed publication. Each {bpref "producer-publication-before-append"}[startup scan] reapplies current policy even to published reports or on listener bind failure. Preserve original profile, executable and store mapping. Require append-only history without `VACUUM` during scans.

Stop at the initial maximum report row ID or inventory error. Failed exports leave later reports eligible. For interruption, failures or later appends, repair explicitly or restart the evaluator. Replaying Start skips the scan.

## Read large retained reports

For {bpref "qualified-acknowledged-range"}[qualified report chunks], keep each response paired with its exact request through retries. Two different byte limits can produce the same final fragment. Serve every offset from the same protected journal history, even when a listener changes. Matching authority labels alone do not establish continuity.

Set `reportReconstructionBytes` on the evaluator and on the scheduler’s evaluator route to allow {bpref "grpc-evaluation-journal-page"}[larger range reads]. For the PostgreSQL reconciler, set `reportReconstructionBytes` at the top level of each {bpref "managed-warm-scheduled-gateway"}[exact or roster visit configuration] and each {bpref "postgres-evaluation-turnover"}[dedicated retry deployment file]. In the gateway, set `remote.reportReconstructionBytes` for direct, scheduled and sharded evaluation reads. Each defaults to 16 MiB. If the evaluator sets `reportAdmissionBytes`, cover that {bpref "qualified-acknowledged-range"}[admission budget] on the server and every required reader. All ranges for one page share the original read deadline, which is 10 seconds for the gateway. The reader assembles a complete report in memory, so account for concurrent reads and repeated source and outcome metadata.

The setting bounds one reconstructed report and separately the combined source and outcome. At the {bpref "grpc-evaluation-journal-page"}[sealed end] both peers need terminal range support for oversized replies. At the {bpref "grpc-evaluation-journal-page"}[open end] an oversized empty page needs source ranges on both peers. The same budget applies to the source alone. With unread reports, {bpref "grpc-evaluation-journal-page"}[component ranges] let newer peers read metadata too large to repeat on every report chunk. SQLite hashes the record on every component request. Allow for this work within the deadline. After interruption retry the same ordinal. A new read begins at byte zero.

# Trigger registry listener

`nix run .#hydra-trigger-registry -- ./registry.json 127.0.0.1:50080` serves the {bpref "native-trigger-registry"}[trigger registry] over trusted h2c. Supply IPv4 or bracketed IPv6 (`[::1]:50080`), stable `authority` and one backend. The app pins both database clients.

To include only one client, run `nix run .#hydra-trigger-registry-sqlite` or `nix run .#hydra-trigger-registry-postgres` with the same arguments. Both packages use the same listener. An absolute `executable` in the configuration takes precedence over the packaged client. For an omitted client, the listener also accepts `HYDRA_TRIGGER_REGISTRY_SQLITE` or `HYDRA_TRIGGER_REGISTRY_PSQL`.

* `"backend": "sqlite"` and absolute `database` for a standalone or gateway-attached listener.
* `"backend": "postgres"` and `postgres` with `service` and absolute `serviceFile` for standalone listeners sharing one writer across hosts.

Listener changes require identical authority, scope, trigger and durable history. Fence writer changes and verify committed history. The standalone client shares one deadline across DNS resolution, connection and RPC. Numeric addresses also work. Only failed connections permit the next resolved address. Retry uncertain operations unchanged against the original history.

For {bpref "native-trigger-registry"}[gateway registration], set `"colocatedGateway": true` on SQLite listeners sharing authority and protected database. Bind distinct ports on `127.0.0.1`. Add `remote.triggerRegistry` with matching authority.

```
"triggerRegistry": {
  "authority": "production-web-triggers",
  "listeners": [{"port": 50080}, {"port": 50081}]
}
```

* Local `host` defaults to `127.0.0.1`, also selected by `localhost`. Each listener’s positive `timeoutMs` defaults to 1000. Retry unchanged at another attached listener. Without one, triggers and recovery reads remain unavailable.
* Share the network loopback namespace, canonical `remote.registry.database` path and one writable history. Preserve its committed prefix through recovery. This setup replaces the jobset-run calls alone. Realization registration, admission and completion retain their configured state access. Another listener can recover a process failure when the shared file remains available.
* For direct PostgreSQL access from the gateway, set `remote.registry.backend` to `"postgres"` and omit `remote.triggerRegistry`.

## Independent registration for a direct pool

For {bpref "native-trigger-registry"}[independent registration], use SQLite for the gateway’s `remote.registry` and configure `remote.evaluationAdmission`. Give each standalone SQLite or PostgreSQL listener its own registration database. Gateways sharing admission must use the same protected SQLite ledger. Omit `triggerRegistry`, notifications, shards, named queues, headless reconciliation and native realization workers.

To enforce fixed registration ownership, add the same optional `scopeOwners` array to every `remote.independentRegistry` before first startup. Each project and jobset pair must occur exactly once and name an authority in `invocationRanges`. Configure each gateway with jobsets belonging to its selected owner. Each serving owner needs at least one scope.

```
"scopeOwners": [
  {"project":"app","jobset":"first","authority":"registry-a"},
  {"project":"tools","jobset":"second","authority":"registry-b"}
]
```

1. Add `remote.independentRegistry` with `authority`, `host`, `port`, optional `timeoutMs` (default 2000) and the complete `invocationRanges` array described below. Start the gateway once with the listener offline. It pins the quota and range plan before failing its startup probe. Their combined SQLite binding, including any scope map, must fit in 16,384 UTF-8 bytes. Verify that the failure was the expected connection refusal.
2. Read the policy from that gateway database. Set the listener’s top-level `admissionPolicy` to the resulting JSON object. Keep the entire quota, including the sorted `scopeOwners` if present. Copy `authority` and `invocationRanges` from the route. Use `hydra-trigger-registry --initialize registry.json` once for this empty owner. Initialization exits without serving.

```
SELECT json_object('ledger', lower(hex(identity)),
                   'quota', json_extract(CAST(binding AS TEXT), '$.quota'))
FROM hydra_web_evaluator_pool CROSS JOIN hydra_scoped_reserved_evaluation_lineage;
```

3. Start the listener normally and restart the gateway. The assignment and policy together have a 32 KiB limit and count toward the 64 KiB RPC request limit. The gateway refuses an unavailable or mismatched listener. The catalog snapshot is unavailable in this mode.

Never run initialization to repair a missing history. Restore the protected prefix and fence the old writer before switching addresses. Keep each scoped trigger with the same owner for all retries, including force comparisons. Quota, producer policy, ledger, range plan and scope ownership are immutable. Existing histories without a map still depend on operator routing. A mapped history requires the same complete map on restart. To deploy a new policy, drain active work and retain the old histories for reads and retries. Provision a separate ledger and registry with fresh journals or coordinated disjoint invocation space. Do not reuse the old owner’s interval.

## Assigning invocation ranges

Standalone SQLite or PostgreSQL registries sharing a journal can use {bpref "native-trigger-registry"}[disjoint ranges]. Before first registration configure identical `invocationRanges` in every `registry.json`. Top-level `authority` selects a registry owner independently of journal identity.

```
"invocationRanges": [
  {"authority":"registry-a","first":1,"last":1000000},
  {"authority":"registry-b","first":1000001,"last":2000000}
]
```

* Unique nonblank owners, at most 1024 UTF-8 bytes each. Nonoverlapping inclusive JSON integer bounds from 1 through 9223372036854775807.
* First use binds all intervals. Reordering preserves the assignment. Changes or omission fail. Exhaustion still permits exact replay and conflict checks.

* Stop older listeners, readers and writers before enabling. Legacy readers can return another owner’s receipt despite allocation checks. Specify `backend`, omit unused settings and avoid unknown fields and null `invocationRanges`.

* Preserve exclusive histories and coordinate manifests externally. Listeners cannot detect forks or conflicting independent manifests. No live repartitioning. Omit ranges for ordinary allocation or `colocatedGateway`.

# Connecting the web gateway

For single evaluators and fixed shards, `hydra-journal-v1:` selects {ref "journal-provisioning"}[protected routing]. Malformed prefixed authorities block attachment. Direct and pooled gateways check identity on Start and reads. Scheduled gateways observe the original attempt while the scheduler starts it. Gateways never invoke Prelaunch.

:::table +header
* * `remote` configuration
  * Required agreement
* * Evaluator
  * Journal `authority`, IPv4 `host`, `port` and profiles per jobset. Match source, arguments and executable. Preserve authority and journal across address changes.
* * Registry
  * SQLite or PostgreSQL `registry` for triggers, registrations and completion. `tools.store` independently selects the transfer origin.
* * {bpref "durable-journal-invocation-allocation"}[Invocation allocation]
  * Share one registry per journal or separate by disjoint ranges as in Kubernetes. A conflicting collision stays pending. Identical bindings look like retries.
* * Exact retry
  * Preserve profile, executable and operation. Single placement fixes the journal at registration. {ref "evaluation-alternatives"}[Alternatives] fix the roster then select the journal at grant.
:::

* New provider on same journal — use a fresh profile key and gateway mapping. Retain prior keys through accepted starts.
* New journal — add the old endpoint to `remote.retainedEvaluators` (e.g. `[{"authority":"old","host":"127.0.0.1","port":50060}]`). Update `remote.evaluator`. Configure each authority once. For `remote.evaluationAdmission` include both before pool opening and exchange roles on restart. Preserve outstanding journals and inputs.

In {ref "named-queue-deployment"}[scheduled mode] the scheduler verifies journal binding, registers selections and recovers grants. Direct gateways register selections and dispatch against fresh guarded assignments only. Recovery without terminal decisions stays pending. Terminal verdicts can outlive in-memory paths. Path and publication recovery require retained observations.

## Share evaluator slots and worker reservations

*Evaluator quota.* Set `remote.evaluationAdmission` to `{"pool":"evaluation","slots":2}` on first open. Gateways share protected database, authority roster, pool and quota.

* SQLite can cover active and retained authorities and fixed shards.
* PostgreSQL requires explicit registry service or routed native worker configuration. It binds evaluation and completion policies before serving, with separate evaluation and realization quotas.

{bpref "detached-managed-evaluator-capture"}[Waiting evaluations] retry. Release requires verified journal evidence of prevention, successful direct producer exit or exact managed cgroup receipt according to route. Refusal alone or missing execution evidence leaves capacity charged.

*Realization quota.* Configure `remote.reservations` such as `{"pool":"realization","slots":2}` on unused SQLite. Gateways on one host share protected database, pool and quota. The combined quota must fit every worker call limit. {bpref "web-native-worker-realization"}[Release] follows checked synchronous response or pre-dispatch rejection. Unavailable replies leave pending calls charged.

Direct shared success stores the {bpref "web-native-worker-realization"}[worker and selected path] for replacement display. Current availability requires store observation or retained publication.

## Publish results and protect the registry

Configure `remote.publication` on unused SQLite for a retained colocated closure.

* Specify a local `store` such as `local` or `local?root=/var/lib/hydra/artifact-store` and a site `destination` label. Require destination trust, import access and indirect root permissions.
* Use absolute protected persistent `rootDirectory` outside recursively scanned root directories. Assign distinct numeric `authority` values to completion registries sharing it.

```
"publication": {
  "destination": "web-artifacts",
  "store": "local",
  "rootDirectory": "/var/lib/hydra/artifact-roots",
  "authority": 1
}
```

Gateways share destination binding and completion policy. Configure `remote.reservations` and `remote.publication` together on first use for both guarantees. Reply loss before preparation leaves work pending and charged. Exact retained preparation can resume without repeating realization.

The site shows recorded success and any producer label. With both reservations and publication configured, the gateway exposes current paths only after checking retention for the entire registered selection. A pending output or lost root withholds all current paths for that run and preserves the recorded decisions. Without reservations, the gateway checks retention for each output.

Preserve registry and roots across restarts. The {bpref "web-native-worker-realization"}[gateway] registers roots without offering release. Coordinate automated reclamation and database promotion separately.

The three-guest `remote-jobset-gateway` VM checks browser submission, output and dependency usability before evaluator closure, and exact trigger replay after gateway replacement with one evaluator launch.

# Splitting one evaluation across hosts

The {bpref "sqlite-static-shard-recovery"}[Lean shard driver] uses native Start and page calls on fixed Iets chunks. Provision the same immutable logical Nix path, input closure and compatible tool versions. Assign authority, origin store, profile and child attempt. Use `ParallelEvaluation.profileFor` to match parent, snapshot, context and geometry.

Require pure evaluation without IFD. The driver restricts options including aggregate rewriting. Establish that staged source, environment and origin implement the declared context. Callbacks may run concurrently with other readers. Replay preserves citation. Make effects replay-safe. Complete reads account for journal positions alone.

:::table +header
* * Web sharding
  * Configuration
* * `remote.shards`
  * Array of `project`, `jobset` and `plan` policies. Share a SQLite registry. Only ordinary jobsets need `remote.evaluator` and `remote.profiles`.
* * `plan`
  * `snapshot`, `context`, absolute `iets`, numeric `depth` and `parallelism`. Supply `workers` in chunk order with `authority`, `host`, `port`, `originStore` and `profile`.
* * {bpref "detached-managed-evaluator-capture"}[Capacity]
  * `parallelism` bounds reader tasks per traversal. `remote.evaluationAdmission` limits producers across gateways. Children release independently of siblings and parent closure.
* * {bpref "sqlite-static-shard-recovery"}[Closure]
  * `remote.shardReplayReports` bounds replay per settled child. For ordinary journals each pass defaults to 100,000 rows. Resume from retained ordinal after reconciliation or restart. Zero blocks nonempty journals.
* * Mixed capture
  * Whole-journal budget bounded by retained inventory limit. Pending details give progress or excess row count.
:::

Change replay budget or reader parallelism across restarts while preserving run and journal identities.

Match jobset source and user options. Append `--pure-eval`, `--option allow-import-from-derivation false`, `--max-jobs 0`, then `--chunks COUNT`, `--chunk INDEX` and `--chunk-depth DEPTH`. Fix `bindingDescriptor` across triggers at `version` 2 with UTF-8 byte arrays for `snapshot` and `context` plus `authority`, `originStore`, `chunk`, `count` and `depth`. Start binds each trigger operation to child journals. Preserve namespaces, source, effective context and origins.

For {bpref "web-shard-orchestration"}[reattachment], reopen the original journal, update `host` and `port` in active `remote.shards` and restart the gateway. Preserve `authority`, `originStore` and `profile`. Require original attempt and binding. Empty replacement journals leave runs pending. Keep any remaining Start route attached to the same journal.

## Upgrade a retained SQLite shard registry
%%%
tag := "upgrade-shard-registry"
%%%

Before upgrading, stop all writers and seal checkers using earlier binaries. Run the current SQLite registry opener once on each retained database before using the seal store directly. It creates the additional tables and preserves legacy receipts without inventing a joint order. Keep earlier binaries fenced because they do not check the roster.

## Replacing a lost shard journal

Use {bpref "web-shard-orchestration"}[explicit replacement] only for open assignments with ordinary reports and no evaluator admission pool. Provision a different protected journal, reserve the invocation there and configure the original chunk profile with its new `bindingDescriptor.authority`. Preserve source, arguments, partition, origin store and effective context. Provide capacity for overlapping processes and control obsolete Start routes independently.

For example, to replace chunk zero of invocation 17 at epoch 1, set `plan.workers[0]` to the new worker. Beside `plan` set `replacements` to an array containing one object. Give it `invocation` 17, `chunk` 0, `expectedEpoch` 1, `previous` equal to the old authority and `target` equal to the full new worker object. With two chunks the new attempt number is 3. Restart the gateway on the original registry. The live plan also governs new triggers.

Keep one current request per replaced chunk until parent closure. Replay it unchanged, even when updating the live listener address. To replace again, use the current authority and epoch as the next comparison. Each chunk commits separately. Omitting `replacements` authorizes no transition. A lost settled journal may still require restoration for replay.

## Mixed report and inventory rows

For {bpref "web-shard-orchestration"}[mixed capture] run `nix build --no-link --print-out-paths .#iets-with-branch-inventory` on Linux. Set top-level evaluator and gateway shard plan `iets` to the same absolute packaged `bin/iets`.

Use direct profiles only. Set positive `inventoryRowLimit` per producer. Add `"branchInventory": {"version": 1, "rowLimit": N}` with matching count to the unchanged version 2 descriptor. Stop arguments after `--max-jobs 0`. The launcher appends `--emit-branch-inventory` and chunk options. Count inventory, reports and diagnostics together.

At finite request seal check inventories for contradictions. Each name still needs positive evidence. Unreported names remain unknown. Overflow can leave a readable prefix without a terminal.

{bpref "web-shard-orchestration"}[Static shards] permit visible builds before closure, staged from cited origins. Success covers configured names only. Preserve evidenced partial failure or certified unsatisfied requests. Unavailable journals stay pending. The fixed plan supplies placements. Coordinate changes and delegated capacity separately. See {ref "distribution-study"}[other discovery backends].

# Remote discovery correspondence

* Attribution. Run `iets` beside its daemon with fixed inputs and context. Bind each report to its invocation. Equal input keys can admit incompatible discoveries. Replacement needs a distinct identity or evidence of one admissible prefix extension.

* Dispatch. A selected positive can justify registration before closure. Assignment still requires current authority and capacity. Stage after assignment if necessary. Establish closure usability at consumption. The {bpref "single-job-controller"}[one-shot controller] pairs one evaluator with local work. Replacement needs durable invocation and report observations.

* Closure. Account for every promised occurrence, for example by invocation and ordinal over the final range. Preserve each acknowledged prefix through covered failures. A terminal can precede the sole report for `b`. Keep `b` unknown and accept the late report under its original authority. Absence requires coverage. Process exit cannot establish delivery.

:::theorem "named-open-range-recovery" (parent := "deployment-refinement") (uses := "qualified-acknowledged-range, sqlite-report-admission") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Visit.OpenVisit.calls, Hydra.Controller.NamedEvaluationMaterialization.Visit.OpenRun.history, Hydra.Controller.NamedEvaluationMaterialization.Visit.OpenRun.selected")
Follow one named evaluation grant through any finite sequence of unmarked single-report pages. Each visit checks the enrollment, ordinary Iets profile, route and assignment, then reads the current SQLite position. Pair each fresh poll with an open relay from the descriptor’s producer attempt and source and a successful page admission. A pending retry must match the earlier relay and can proceed without another producer call. Require a common authenticated stream with protected bytes through the requested ordinal. Later rows need not yet exist. The grant supplies the parent identity for registration. The deployment must justify the producer’s association with that parent.

For completed registration loops, supply the prior query contract, one ordered registry history and the actual outcome of each checkpoint write, including writes with lost replies. A published checkpoint advances the cursor by one. Retrying an unpublished page returns the same evidence and keys in order. At a fresh ordinal, a repeated name reaching a successful loop adds no registration. Assume each reopened cursor reflects the published writes. The recovered prefix then has exactly the ordered requests of a single scan. A first answer supplying a selected output retains its original ordinal, parent key and evidence even while the stream remains open.

A reply with the wrong attempt, source or starting ordinal fails at the scheduler poll. Other pages outside the session’s acceptance conditions cannot yield a successful poll. An acknowledged append after a completed loop yields a normal scheduler return.
:::

:::proof "named-open-range-recovery" (uses := "named-report-visit, sqlite-report-admission")
Recover each page from its qualified relay and the absolute byte position. Replay the prior-name lookup over the durable prefix. Append only published visits to the saved receipts, retaining every positive registration in the registry history. Compare retries in their common continuation. For a first selected output this supplies the registry calls and membership used by {bpref "registered-worker-start"}[direct launch]. That step still requires an actual grant, worker checks and Start. An unmarked page alone cannot establish the producer’s state at Start.

The SQLite fixture reopens the scheduler’s report sweep between pulls. It rejects stale, future, foreign, conflicting and misnumbered pages. Only the evaluator endpoint is scripted.
:::

:::theorem "named-report-checkpoint-membership" (parent := "deployment-refinement") (uses := "sqlite-report-admission") (lean := "Hydra.Controller.NamedEvaluationMaterialization.Visit.History.polled_origin, Hydra.Controller.NamedEvaluationMaterialization.Visit.History.admitted_origin, Hydra.Controller.NamedEvaluationMaterialization.Visit.History.saved_iff")
Consider one {bpref "sqlite-report-admission"}[authenticated history] with arbitrary page boundaries. Take any positive registration in that history, including one with a lost reply whose registry effect is known. The exact intent and key occur among the receipts of committed pages if and only if the checkpoint has passed the cited ordinal. The registry replays that key even when the checkpoint still excludes the row. Neither conclusion requires a seal or another successful read.

The cited registration pass starts at the final state of the poll that returned the first answer. The checked evidence links the cited ordinal either to an admitted live page or to the exact prefix of a retained pending page, including its marker. Its job and selected output supplied the original evidence. This depends on the assignment, authenticated prefix for every poll, prior-name lookup and registry and checkpoint outcomes. It establishes no ordering of unobserved rows or availability of later pages.
:::

:::proof "named-report-checkpoint-membership"
Find the registration in the ordered calls of a visit. The actual read and the poll agree on rows, so the page index plus the prior checkpoint gives the absolute ordinal. A committed receipt must cite a committed row. Conversely, once that row is committed its name suppresses every later occurrence. The request must therefore belong to the committed prefix, where the registry fixes its exact key.

In `RegistrationPages.lean`, one page contains `x`, `x`, `y`. The first checkpoint fails after the three registrations for `x.dev`, `x.out` and `y.out`. Reopening one row at a time from the retained page commits both occurrences of `x` and then `y` without contacting the scripted producer. Before `y` is committed, the prior-name query returns the first `x` and no `y`. Range readback distinguishes the two `x` rows by a trailing space. All three registrations keep their original keys, ordinals and evidence. In a separate SQLite run, the three-row page carries a seal counting four rows. After the first append fails and the producer is replaced, the three admitted rows replay one at a time with the same marker. The unseen fourth predecessor row is refused even with that marker.
:::

:::theorem "remote-discovery-refinement" (parent := "deployment-refinement") (uses := "accepted-report-prefix, job-membership, reference-closure, report-delivery-refinement, open-report-membership, qualified-acknowledged-range, named-report-checkpoint-membership") (lean := "Hydra.Evaluator.ReportDelivery.State.exact_retention_iff, Hydra.Controller.NamedEvaluationMaterialization.Visit.checkpoint_delivery_refines, Hydra.Controller.NamedEvaluationMaterialization.Visit.open_dispatch_usable")
Under one compatible invocation witness, single-invocation report delivery retains exactly the delivered events across arbitrary finite omissions, retries, and reorderings (`exact_retention_iff`), and becomes ready at a marker iff the marker and every ordinal below its report count have arrived. For an attributed checkpoint history with sealed coverage (`checkpoint_delivery_refines`), every positive registration sits in the saved receipts iff the checkpoint has passed its ordinal, replays the same key idempotently from the registry, traces back to its exact poll admission, first-occurrence row, and intent supply, and covers the full ordered scan at any drained seal. From a committed open report without requiring a terminal seal (`open_dispatch_usable`), dispatch recovers the exact registration intent, evidence, replayable key, and acknowledged checkpoint write while a coherent retained closure at the consuming store certifies usability of the selected roots.
:::

:::proof "remote-discovery-refinement" (uses := "evaluation-replacement-reports, sqlite-report-admission, postgres-first-report-admission, managed-warm-selection-recovery, accepted-report-preservation, named-open-range-recovery, qualified-acknowledged-range")
`ReportDelivery.State.exact_retention_iff` proves exact retention by induction over finite event prefixes against a witnessing inbox state whose positions agree by name and satisfy the marker range bound; `ready_iff_all_positions` combines marker retention with position completeness. `Visit.checkpoint_delivery_refines` pairs these delivery laws with `History.saved_iff`, `History.admitted_origin`, and `History.drained` over the attributed SQLite history. `Visit.open_dispatch_usable` composes `OpenRun.selected` with `Retained.usable` under a coherent consuming-store observation.
:::
