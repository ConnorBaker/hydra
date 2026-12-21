import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Headless and browser queues" =>
%%%
tag := "headless-admission-deployment"
%%%

The scheduler admits registered work. Its CLI has no general flake submission command.

:::table +header
* * Entry point
  * Effect
* * {ref "nix-grpc-store-deployment"}[nix-grpc-store]
  * Submit supported builds to an independent farm.
* * {ref "lean-grpc-endpoints"}[`Plan`]
  * Supply work, alternatives, capacity and load. The caller owns reservation and dispatch.
* * `hydra-run`
  * Run a single selected output directly.
* * {ref "reconciliation-deployment"}[Headless queue]
  * Enroll a trusted intent for durable admission.
* * {ref "named-queue-deployment"}[Browser queue]
  * Register a configured jobset trigger. Check {ref "scheduler-reports-deployment"}[admission] and {ref "named-build-output"}[output delivery] separately.
:::

The fixed greeting builds *without sandboxing* in a private Nix store. Use a regular user on trusted `x86_64-linux` or `aarch64-linux`, flakes, IPv4 loopback and a writable executable temporary directory without `#` or `^` in its path. Run from the checkout root.

```
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix run .#hydra-headless-example
```

`examples/headless/` evaluates with Nix. `Register.lean` enrolls the derivation. Planner, authority and worker use loopback gRPC. The driver trusts foreground completion to cover all charged work, checks output and a free slot after retry, then removes the store and SQLite files on normal exit. Remote workers need input access and a delivery route.

* *Single output.* See `nix run .#hydra-run -- --help`. Pass trusted Iets reports, source attribution and selection to `hydra-run schedule`. Pipe its JSON to `hydra-run agent NIX NIX-STORE STORE STORE-DIR` with the derivation present. Require `work.realization.status` equal to `realized`. Null work can exit zero.
* *Enrollment.* Open the {bpref "named-report-checkpoint"}[registry] with `SQLiteRealizationRegistration.openRegistration`. Call `ensure` with a unique intent, placement descriptors and demands. Retry the exact intent. See `lean-tests/gateways/LaunchScope.lean`. Provision inputs and {ref "named-authority-deployment"}[direct workers]. Run `reconcile` and `execute-realizations` separately.
* *HTTP trigger.* Restrict the {ref "local-scheduled-comparison"}[loopback gateway] to authorized clients. HTTP 202 confirms registration. Reuse token and body only for retries.

```
curl -i --json '{"force":false,"triggerId":"ci-42"}' http://127.0.0.1:8091/api/v1/jobsets/compare/iets/trigger
```

The experimental Rust `hydra-ad-hoc` socket grants trusted upstream daemon access. Initialize coordinator, queue runner and builder. For a derivation already in the coordinator store run

```
nix-store --store unix:///run/hydra-ad-hoc/socket --realise "$drv"
```

# Configuring reconciliation
%%%
tag := "reconciliation-deployment"
%%%

`nix run .#hydra-scheduler -- reconcile ./queue.json` serves one {bpref "durable-queue-admission"}[admission scope]. Nix supplies SQLite. Append `--once` for one pass.

Continuous polling can {bpref "sqlite-held-service"}[skip one wait] on a registration file modification time change with `"wakeOnRegistrationChange": true`. Use local storage with bounded metadata reads. The default, single passes and identical registration and ledger path strings disable this check. Changes can coalesce or go unseen. Keep polling and separate execution loops. Two consecutive waits cannot be skipped in one run.

```
{
  "registrations": "/var/lib/hydra-scheduler/registrations.sqlite",
  "ledger": "/var/lib/hydra-scheduler/ledger.sqlite",
  "pool": "evaluation-and-realization",
  "slots": 2,
  "evaluationScopes": ["ci"],
  "forecast": "/var/lib/hydra-scheduler/forecast.json"
}
```

The example sets a {ref "prepared-forecast-deployment"}[forecast file]. Omit `forecast` to use hard limits alone. For a separate planner or bounded RPC windows, see {ref "remote-placement-deployment"}[remote placement].

## Register work and withdraw offers

:::table +header
* * Registration
  * Placement and key
* * Explicit run or realization
  * `placements` entries carry `id`, `worker`, decimal string `operation` and `claimant`, and exact `descriptor` string.
* * Scheduled gateway
  * Expand `evaluationPlacement` or ordered `evaluationPlacements` using the allocated invocation.
* * Evaluation
  * SQLite positive signed range.
* * Realization
  * Initialize the registry with `DurableQueue.firstRealization` through `DurableQueue.lastRealization` (upper unsigned half).
:::

Unit-slot workers share the logical grant ledger and interpret retained descriptors. Live eligibility and revocation require separate authority.

Enable {bpref "durable-queue-admission"}[retirement-aware admission] with `"withdrawals": []`. Keep this field on all schedulers at every restart. An empty array preserves prior fences. The trusted startup policy can include `{"request":"17","generation":"0","operation":"41","claimant":"21","descriptor":"original"}`. Use canonical decimal strings and the original descriptor verbatim.

* Omitting a scope defers work. A matching record vetoes fresh preparation.
* Withdrawing an exact prepared first grant requires ledger confirmation. An earlier winning grant retains its dispatch and settlement.

## Choose slots or named capacity

Use a separate ledger, replace `slots` with `"resourceLimits": [{"name":"shared-io","maximum":2}]` and omit `withdrawals`. Each placement carries explicit `demand`, for example `[{"name":"shared-io","units":1}]`. Omitted dimensions cost zero.

Scheduled web evaluation requires positive demand. A realization can hold a grant with empty or all-zero demand. To bound concurrent builds, charge every eligible placement on the limiting resource.

## Bound scans and preserve the registration history

* *Scan.* Omit `registrationPageSize` for full mixed enrollment or set 1–256 for {bpref "remote-queue-placement"}[paged reads] with local or remote planning. With paging, each sweep visits one evaluation scope or the realization registry, so a single pass can leave capacity unused. Budget row bytes and pending proposal recovery separately.
* *Continued arrivals.* Choose paging for regular turns across sources. Full enrollment lets the planner compare both classes together. Under first fit, earlier evaluation scopes can take every available slot. Without paging, newer requests can fill successive remote windows ahead of an older request.
* *Round.* With paging, the ledger retains the turn and per-source cursor. An indexed final key per source defers new appends to the next round. Wire truncation preserves the unsent tail for requests that fit individually. Older rows get another turn under advancing scans, append-only enrollment and a common writer protocol. Grants still require eligibility, capacity and authority progress.
* *Restart.* Preserve scopes, ledger and one writable registration history. First use pins both registration role identities. Move them with the history. Use a fresh ledger for independent histories. Migrate requests and preparations predating the binding explicitly.

# Admitting retained PostgreSQL work
%%%
tag := "postgres-ordinary-admission-deployment"
%%%

Run one local planning pass with `nix run .#hydra-scheduler-postgres -- reconcile ./issuer.json --once`. This command admits work on a provisioned ordinary named pool. It neither registers new work nor contacts a worker. Run `execute-realizations` separately with its own worker configuration for compatible held grants.

Use two protected libpq services on fixed writable primaries. Supply absolute service file paths and set `target_session_attrs=read-write` in each service. Replace the three placeholders with the independently saved hexadecimal identifiers. The two distinct registration origins each encode 32 bytes. The ledger history encodes 16 bytes.

```
{
  "registry": {"service":"registrations","serviceFile":"/etc/hydra/issuer.conf"},
  "evaluationOrigin": "<evaluation-origin>",
  "realizationOrigin": "<realization-origin>",
  "evaluationScopes": [],
  "ledger": {"service":"reservations","serviceFile":"/etc/hydra/issuer.conf"},
  "ledgerHistory": "<ledger-history>",
  "pool": "ordinary",
  "resourceLimits": [{"name":"cpu","maximum":3}],
  "admissionBatch": 16
}
```

* *Installation.* Follow the {bpref "postgres-first-report-admission"}[source and ledger binding] in `lean-tests/control/NamedReconcile.lean`. Initialize both empty registries and the ordinary pool. Use `PostgresAdmission.Identity.freshOrigin` and preserve the identifiers outside the services. Call `provisionSource`, `provisionLedger`, `provisionCaller` and `provisionEnrollment` in order. A trusted principal must `retain` each original registration, placement and worker before the issuer can prepare the corresponding call.
* *Scope.* Match the original pool, limits and complete evaluation roster. An empty roster visits realizations only. Set `admissionBatch` from 1 through 256. Each pass recovers pending proposals independently of its fresh registration page. Keep both histories authenticated, unforked and stable through every effect. A copied history can carry the same identifiers.
* *Results.* Read the {ref "scheduler-reports-deployment"}[admission events] on stdout. A policy deferral reports `deferred`. A recorded assignment reports `grantReceipt` with stage `submission` or `recovery`. Neither a zero exit code nor a receipt establishes execution. After an uncertain result, repeat the pass against the original histories. Preserve the journal even if the page has advanced.

## Serving independently scheduled PostgreSQL jobsets
%%%
tag := "managed-jobset-portfolio"
%%%

Use one gateway for several {bpref "web-named-queue"}[independently scheduled jobsets]. Provision each jobset as in `deploy/helm/hydra/README.md`. Use distinct evaluator authorities, registration origins, ledger histories and worker wire histories. Separate databases on the same PostgreSQL server are sufficient. Keep each reconciler and scheduler on its original protected histories. Claimant IDs, trigger tokens and invocation numbers can repeat across jobsets.

Put each jobset’s `registry`, `profiles`, `evaluator` and `managedWarmQueue` under its own inner `remote`. Include any `namedPublication` or `reportReconstructionBytes` there. To combine two single-jobset configurations, run

```
jq -s 'if any(.[]; (.jobsets | length) != 1) then error("expected one jobset per file")
       else {jobsets: map(.jobsets[0]),
             remote: {readinessBudgetMs: 300,
                      managedWarmQueues: map({project: .jobsets[0].project,
                                              jobset: .jobsets[0].name, remote})}}
       end' alpha.json beta.json > gateway.json
nix run .#hydra-web -- ./gateway.json
```

The gateway checks static configuration and exact scope coverage before listening. On first use of a scope it opens that scope’s histories and checks the installed transfer policy. A failed open can be retried by a later request to the same scope. Keep the original policy, histories and identities immutable after a successful open.

The launcher and managed Helm gateway probe `GET /api/v1/ready`. A portfolio returns HTTP 200 when at least one scope supplies its own registration summary within `remote.readinessBudgetMs` (default 300 ms). Otherwise it returns 503. Keep the positive budget below the caller’s timeout. The launcher allows 500 ms and the chart allows four seconds. A pending registration probe can be shared with a later request. The budget bounds waiting for probe results. It does not cancel a database query. A gateway without a portfolio requires a successful jobset listing, which may be empty.

Use `GET /api/v1/jobsets/PROJECT/JOBSET/ready` to probe one configured scope and `GET /api/v1/jobsets/PROJECT/JOBSET/operations` for its Operations response. Unknown scopes return 404. A successful registration read establishes no writer, evaluator or worker availability. Enable `readRouteHolds` on an individual managed queue only when every reader may see its whole destination count. The combined list, steps and Operations require every scope and therefore can fail while healthy jobsets continue to accept requests.

# Scheduling a browser trigger
%%%
tag := "named-queue-deployment"
%%%

The gateway records triggers and shows progress, claims and decisions. A launch claim means work may have started.

:::table +header
* * Component
  * Contract
* * SQLite
  * Gateway and scheduler share a fresh `remote.registry` and separate ledger. Preserve both across restarts. Drain untracked holds and fence old launchers before adopting an existing pool.
* * Worker
  * Local ledger or {ref "named-authority-deployment"}[remote authority] for direct execution.
* * Evaluator
  * Local or remote durable journal. Match the provisioned authority across gateway, queue and selection rules for protected journals. Set `enablePrelaunch` on that queue route.
* * `hydra-web-gateway`
  * Requires SQLite access for scheduling. No local evaluation or realization runtime. With explicit absolute producer `iets` paths omit `tools`. Otherwise supply `tools.iets` or `HYDRA_WEB_IETS`. A `nixEvalJobs` profile binds that executable instead. The bundled launcher supplies direct-mode defaults.
:::

Map `example/main` to profile `main` at authority `east`. Add this fragment under `remote`. The `worker` field labels a planner alternative. Omit `shards`, `evaluationAdmission`, `reservations`, `realizationWorker` and `publication` there and top-level `workers` and `realizationPlanner`.

```
"namedQueue": {
  "ledger": "/var/lib/hydra-scheduler/ledger.sqlite",
  "pool": "ci",
  "resourceLimits": [{"name":"jobs","maximum":2}],
  "evaluationPlacement": {"worker":"east","operation":"17","claimant":"7",
                          "demand":[{"name":"jobs","units":1}]}
}
```

## Match the queue to the gateway

Set `queue.json` field `registrations` to the absolute `remote.registry.database`. Copy `ledger`, `pool` and `resourceLimits` from `namedQueue`. Encode each web scope as a compact JSON pair inside a string. Match all retained selections per authority and profile. Use distinct IDs and operations within each rule. This example shares the daemon. Otherwise provide derivation closure access and actual store selectors.

```
"evaluationScopes": ["[\"example\",\"main\"]"],
"evaluators": [{"authority":"east","claimant":"7","host":"127.0.0.1","port":50060}],
"materialization": {
  "reportPage": 32,
  "selections": [{
    "authority":"east","profile":"main","name":["ci","job"],"output":"out",
    "originStore":"daemon","storeDir":"/nix/store","placements":[{
      "id":"local","worker":"builder","operation":"42","claimant":"19",
      "profile":"build","targetStore":"daemon","demand":[{"name":"jobs","units":1}]
    }]
  }]
},
"realizationWorkers": [{"claimant":"19","host":"127.0.0.1","port":50070}]
```

## Check worker eligibility before granting
%%%
tag := "queue-eligibility-deployment"
%%%

Enable `realizationEligibility` on every named issuer. Older binaries can ignore it. Match each `realizationWorkers` claimant, host and port exactly once. Require distinct endpoints. Copy each launch scope’s profile key, store selectors, directory and systems.

```
"realizationEligibility": {
  "nix": "/run/current-system/sw/bin/nix",
  "nixStore": "/run/current-system/sw/bin/nix-store",
  "workers": [{
    "claimant": "19", "host": "127.0.0.1", "port": 50070,
    "launchScopes": [{
      "key": "build", "originStore": "daemon", "targetStore": "daemon",
      "storeDir": "/nix/store", "systems": ["x86_64-linux"],
      "metadataStore": "daemon"
    }]
  }]
}
```

:::table +header
* * Check
  * Scope and failure
* * Metadata
  * Use absolute scheduler tool paths. `metadataStore` supplies a trusted `nix derivation show` view. Omission or null selects the origin on the scheduler host. For private origins use an exact replica. `local` can differ across hosts.
* * {bpref "named-realization-eligibility"}[Batch reuse]
  * Pin source and physical store for the batch. Cache up to 256 documents and 8 MiB of original UTF-8 JSON. Larger documents still undergo validation.
* * Budget
  * {bpref "remote-queue-placement"}[Page size] bounds new rows. Budget alternatives, replay, bytes and latency separately. Checks precede capacity planning and the `workerLocality` deadline. Even a small `workerLocality.maxOffers` cannot prevent a stalled lookup blocking the loop.
* * {bpref "named-realization-eligibility"}[Eligibility]
  * Query failure or unsupported system withholds the offer. The check stages nothing. Workers still prepare inputs. A grant fixes the worker.
:::

## Enroll and drain a worker
%%%
tag := "executor-operator"
%%%

Before accepting work, use the {bpref "direct-gateway-placement"}[operator command] to control which configured routes can receive grants. Initialize the empty named queue with `nix run .#hydra-scheduler -- reconcile ./queue.json --once`. Add `"executorDirectory":{"psql":"/absolute/path/to/psql"}` to the queue file. Configure a dedicated PostgreSQL writer in libpq for the operator and scheduler. For the builder above, register its current instance as follows.

```
umask 077
export PGSERVICE=hydra_directory
hydra_directory() { nix run .#hydra-scheduler -- directory ./queue.json "$@"; }
hydra_directory provision
hydra_directory show realization 19 > builder.json
hydra_directory register builder.json node-1 127.0.0.1 50070
```

For the evaluator, use `hydra_directory show evaluation 7 east > evaluator.json` then `hydra_directory register evaluator.json node-2 127.0.0.1 50060`. To begin draining the builder, run `hydra_directory show realization 19 > current.json`, inspect it and run `hydra_directory drain current.json`. Read again before `withdraw` or another `register`. Draining and withdrawal remain available after removal from the roster. Neither revokes a grant or stops a submission already past its last check.

## Show the winning worker’s output

After success the {bpref "scheduled-evaluator-selection"}[gateway] shows `reportedPath` only for a unique matching evaluator entry whose path begins with `/`. Floating outputs can show only the derivation. By default `outputPath` and `publication` stay empty.

For {bpref "scheduled-evaluator-selection"}[worker observations], copy `realizationWorkers` into `remote.namedQueue.resultWorkers` alongside evaluator placement.

```
"resultWorkers": [{"claimant":"19","host":"127.0.0.1","port":50070,"timeoutMs":500}]
```

Keep one trusted route per observed claimant bound to the same ledger, scope and worker. Per detail request, all worker calls share one second. Route `timeoutMs` can shorten a call. Page and database latency remain separate.

The exact winning assignment can supply `outputPath` in the target store even for a floating output. An unreachable worker, timeout or lost binding can leave a successful status with only the report. Cached success can outlive the bytes. Neither path establishes availability or publication.

## Initialize the ledger and run the scheduler loops
%%%
tag := "queue-loops-deployment"
%%%

Initialize with `nix run .#hydra-scheduler -- reconcile ./queue.json --once`.

* *Local worker.* In `ledger` set `backend` to `named-sqlite`, `claimant` to `"19"`, `durableLaunches` to `true` and `database` to the ledger path. Match pool and limits. Omit `slots`. Configure `launchScopes` for `build`, both selectors, directory and systems. Preserve profiles, stores, charges, routes and claimants for outstanding grants.
* *Managed cache.* For `managedNix` with `launchScopes[].derivationCache`, use `local` for selection `originStore`, placement `targetStore` and both scope selectors. Set the cache URL on the worker. After a miss, wait for {ref "producer-cache-deployment"}[publication] and negative cache expiry. Retry `execute-realizations` on the same grant. The charge and launch permission survive the miss. Retry rechecks partial transfers.

For a scheduled deployment, the {ref "local-hydra-deployment"}[supervisor] runs three loops. To run them independently, start the web, evaluator and worker services, then run the commands below. With `--once`, repeat all three until progress. Registration can precede admission by several passes.

```
nix run .#hydra-scheduler -- reconcile ./queue.json
nix run .#hydra-scheduler -- execute-evaluations ./queue.json
nix run .#hydra-scheduler -- execute-realizations ./queue.json
```

The evaluation and realization consumers revisit {bpref "headless-named-realization-consumer"}[held grants] in separate rounds. Set `evaluationBatch` and `realizationBatch` to 1–32 each (default 8). Both route types accept `timeoutMs`. A grant behind the cursor or above the round’s upper request ID waits for a later round.

With `materialization` configured, the {bpref "headless-named-evaluation-consumer"}[evaluation consumer] scans initial grants with unfinished {bpref "named-report-checkpoint"}[report processing], even after release. Each visit reads at most `materialization.reportPage` reports (1–256, default 32). The consumer first {bpref "sqlite-report-admission"}[accepts the page] in the reservation ledger, then registers selected outputs and advances the checkpoint. A smaller page limit splits a saved page across visits. A larger limit still stops at its end. Keep journals through consumption.

Before upgrading, stop all older writers and reconcile any interrupted registrations with the original journals and ledger. The new pending table cannot reconstruct a page that an older writer registered without checkpointing. Protect it together with the checkpoint, grant and registration histories.

Continuous mode can revisit a productive grant within the same inventory batch. Each grant can request at most 256 report positions per batch, which allows eight pages at the default size. Additional visits may start within the shorter of one configured poll interval and one second. Calls already in flight can finish later. Busy batches can count the time spent toward the next poll. An idle page, a failed visit or a completed grant ends that round’s work for the grant. Held grants proceed concurrently. The `--once` mode reads at most one page per grant.

See the {ref "check-report-backlog"}[backlog check] for the page bounds and the comparison with `--once`.

Upgrading from v1 restarts the affected scans. Existing grants, report offsets and terminal markers survive.

## Register one family of outputs

For a dedicated headless SQLite queue, `execute-evaluations` can register one {bpref "registered-worker-start"}[joint selection] per job. Pin the registration source to the named ledger before enrollment. Use one protected evaluator through `evaluationPlacement` with ordinary Iets reports and a prepared local derivation. The caller supplies the same selection object in the original enrollment’s `selections` and the queue’s `materialization.selections`. For example, replace the placeholder with the provisioned journal identity.

```
{"joint":[{"authority":"JOURNAL_ID","profile":"ci","name":["ci","pkg"],"outputs":["dev","out"]}]}
```

Use distinct names in increasing order. Configure the policy before the first sweep and keep it fixed. A missing member prevents registration of the family. The scalar array format remains available on ordinary queues. Keep dedicated policies separate. The scalar scheduler reserves `jointReport` and selection strings such as `^joint:["dev","out"]` for families. Check existing opaque identifiers before upgrading.

Without a target the policy above stops at registration. The opt-in {bpref "registered-worker-start"}[scheduler visit] requires a dedicated, already activated evidenced SQLite unit pool and a `--serve-joint` worker. Keep that pool separate from the named evaluator ledger, all scalar jobs and any other allocator. Verify the worker's exact allowed descriptor, store and registry before admitting work. An unserviceable grant can hold its slot indefinitely.

Before enrollment add a `target` object alongside `joint` in both copies of the selection policy. Copy `history`, `scope`, `boundary`, `claimant` and `destination` from the protected worker configuration. Set `directory` to its canonical `retentionDirectory`, and `operation` to a stable decimal string identifying the first proposal. This policy fixes one target for the queue. A fresh unit ledger binds to the original source on the first admission. Preserve its bindings and never substitute a new history for an uncertain command.

For one already registered family use a separate file with exactly one top-level field `jointRealization`. Its value is an object with all of the following fields.

* `sqlite`, `registrations`, `ledger`, `pool`, `resourceLimits`, `history` and `scope` identify the SQLite executable, original registrations and named evaluator ledger. Use absolute paths. The history and scope here are the evaluator's pins.
* `policy` repeats the complete selection object including the worker target. `rule` repeats one exact member of its `joint` array. `invocation` and `attempt` are decimal strings naming the registered evaluator attempt.
* `database`, `unitPool` and `slots` match the worker's database, pool name and decimal slot limit. `host` and `port` give its trusted IPv4 address and numeric port.

```
hydra-scheduler reconcile CONFIG --joint --once
hydra-scheduler execute-realizations CONFIG --joint --once
```

Reconciliation considers the registered child using one unit for the entire family. Repeat the same admission after a capacity deferral. Repeat execution on `waiting`. `settled` confirms the worker response and release observation. `historical` confirms the saved handoff and absence of the hold without checking current artifact availability. After an error, recover against the same histories and configuration. Keep successor protection active through settlement and any subsequent use.

## Release capacity after execution
%%%
tag := "queue-settlement-deployment"
%%%

Both roles charge one unit. Two units permit overlap. One forces realization to wait for evaluator settlement.

:::table +header
* * Policy
  * Release and decision
* * Direct
  * `trustDirectSuccess` defaults to false on evaluator routes and worker `ledger`. Set it only when success covers descendants and delegated builds. Otherwise successful returns can exhaust capacity. Lost contact after a claim can leave a charge without relaunch permission.
* * Managed
  * Omit direct trust with `managedNix`. Prepare the local store and establish whole-attempt settlement. A verified failed command can release capacity while leaving work pending.
* * Terminal failure
  * Set `ledger.terminalJoinedFailure` consistently across the protected boundary. Requires status-only `named-sqlite`, `managedNix`, durable launches and assigned claimant.
:::

With terminal failure enabled, recovery can fail the claimant’s current assignment on a retained nonzero exit of the exact command, including infrastructure failures. Timeout, silence or quiescence alone cannot justify failure. Uncertainty preserves the charge. RPC timeout does not bound recovery.

The named SQLite realization consumer can {bpref "headless-named-realization-consumer"}[release a superseded or terminal unused hold] while its old worker route is offline. Keep the launch journal and reservation ledger in one protected history. Current work still needs a configured route. A claim, a lost history or a different scope supplies no unused evidence.

## Offering a choice of evaluator journals
%%%
tag := "evaluation-alternatives"
%%%

One trigger selects one provider. Alternatives choose a journal for that provider. Use separate jobset profiles to compare providers. Alternatives neither shard work nor switch providers.

* *Placement.* Replace `remote.namedQueue.evaluationPlacement` with nonempty `evaluationPlacements`. Add `authority` to each entry. Require distinct {ref "journal-provisioning"}[journal identities], worker labels and operations. Give each positive demand fitting the pool. Independent limits permit spillover.
* *Routing.* List each endpoint once across `remote.evaluator` and `remote.retainedEvaluators`. Match authority, host, port and claimant in queue `evaluators`. Set `enablePrelaunch` to `true`. Match profile, executable, arguments and stable source on every evaluator.
* *Rollout.* First use pins `materialization.selections`. Include every eligible authority and profile before the first sweep. Merely adding a route cannot extend policy. For builder choice, list compatible `placements` per rule and route claimants in `realizationWorkers`. Share one protected ledger directly or via {ref "named-authority-deployment"}[claimant authorities]. See the {ref "named-competition-check"}[placement check].
* *Replay.* Registration fixes ordered roster, profile, operation token and selections. The page stays pending until the {bpref "scheduled-evaluator-selection"}[original grant] selects the {bpref "scheduled-evaluator-selection"}[journal]. Preserve routes, profiles and histories even after release. New preferences cannot move accepted runs.

# Scheduler reports
%%%
tag := "scheduler-reports-deployment"
%%%

Set `reportAuthority` to a stable nonempty label shared across one ledger. {bpref "durable-queue-admission"}[Versioned JSON Lines] replace compact stdout grants. Diagnostics stay on stderr. Events omit descriptors, claimant IDs and errors.

* Join on `authority`, `pool`, `request`, `generation` and `operation`. Each process labels session, sweeps and planning batches.
* Choose at most one of `forecast`, `recordingForecast`, {bpref "queue-worker-locality"}[`localityForecast`], {ref "worker-locality-deployment"}[`workerLocality`] or a Lean {bpref "queue-recording-forecast"}[live comparison]. Local `mode` is `forecastConfigured` with a comparison and `inline` without. External planning always reports `remote`.

Version 1 `planning` events report {bpref "validated-placement-candidates"}[`phaseAdvice`] for a configured comparison with `status` equal to `proposed` and nonempty `selections`. Failed planning or binding omits it.

:::table +header
* * Batch result
  * Meaning
* * `unavailable`
  * Missing input or plan, incomplete estimates, timeout, rejected reply, nondecreasing offer scores on a move or a `perStore` tie or increase.
* * `declined`
  * Validation or restoration failed, including reordered work.
* * `preserved`
  * Restoration removed forecast charges and kept placements.
* * `changed`
  * At least one alternative changed, even on the same machine.
:::

`elapsedMs` covers planning, comparison and validation. Selections keep hard charges. Check `admission` for grants. A change proves neither causation nor speedup. Neither `changed` nor `forecastConfigured` identifies accounting or proves a group call. Singletons can move without one.

# Recover an evaluation attempt
%%%
tag := "queue-recovery-deployment"
%%%

Identify the current grant and its owning journal before recovery.

## Sealing an unused evaluator attempt

Use a {ref "journal-provisioning"}[protected journal] and headless named queue with authorized supersession. Browser runs follow only the original grant and its citations.

* One allocator reserves distinct attempts across keys and replacements. Separate authorities require disjoint journals. Controllers share one protected ledger with immutable receipts and strictly increasing assignments. Preserve profile, executable, token, journal binding, outcome and receipt provenance. Fence former writers before replacing authorities.
* Run `nix run .#hydra-scheduler -- execute-evaluations ./queue.json` continuously or repeat with `--once`. The {bpref "headless-named-evaluation-consumer"}[consumer] checks the original grant and route. For absence or a reserved cancellation marker the ledger checks together that the old assignment is held and another operation won a later assignment for this request and generation. Reject a shared journal attempt.
* Atomic binding and sealing competes with delayed Start. Retry lost replies at the same journal. Release requires a created or replayed {bpref "headless-named-evaluation-consumer"}[receipt], matching zero-report terminal without a producer join and ledger rejection of the stale assignment.
* For offline receipt recovery, set `prelaunchJournal` on a protected route with `enablePrelaunch`. Use an absolute path to the same authoritative local SQLite journal. The scheduler can {bpref "headless-named-evaluation-consumer"}[observe an already committed receipt] even if the listener is down. A missing receipt leaves recovery on the protected RPC path.

Ordinary begin can win without launching. Preparation failure can leave the marker without a receipt. A hold can persist indefinitely. Running producers need independent quiescence evidence.

## Replacing an interrupted headless evaluation

{bpref "headless-named-evaluation-consumer"}[Replacement] requires a current charged grant and authorization for another producer. Budget both full demands and charge every bounded resource positively.

Use the initialized `execute-evaluations` queue, linked absolute `registrations` path and {ref "journal-provisioning"}[protected route]. Browser-pinned registries and enrollments with `evaluationPlacement`, `evaluationPlacements` or `selections` are ineligible even without report sweeping.

Save `replacement.json` before submission. Coordinate new identities across writers.

* Copy old `request`, `generation`, `operation`, `claimant`, `expected`, `assignment` and exact `descriptor` including its resource binding. Encode identities as integers (`"claimant":17`), absent expectation as `null`.
* Supply a fresh integer `nextOperation` and a 32-byte `nextToken` in a JSON array. Choose a higher unused attempt in the same invocation.
* Supply the integer `nextAttempt` to keep the journal. The scheduler must observe the original attempt open and the target attempt unused.
* Alternatively, supply `nextAt` with `authority` and integer `attempt` to choose an independent protected journal configured for the same claimant. Keep the original route configured so the scheduler can recognize the charged predecessor. The scheduler checks the new journal and can proceed while the original journal is unreachable.
```
nix run .#hydra-scheduler -- replace-evaluation ./queue.json ./replacement.json
nix run .#hydra-scheduler -- execute-evaluations ./queue.json --once
```

The ledger compares the pending assignment and charges the successor with the same claimant, profile binding and demand. Exact retry recovers the printed assignment, possibly historical. The new journal must have its own authority identity and protected history.

Repeat the second command to advance bounded pages through Start and settlement. The command can advance the successor and still report an outage of the original journal. The original grant stays charged until its own release evidence arrives. Automatic registration can finish an accepted original page. Replacement prevents admitting another original row or seal. Read successor reports separately.

## Retrying a sealed managed failure

Use {bpref "postgres-evaluation-turnover"}[explicit retry] only when authorized to leave this request pending after the exact failed occurrence. Authenticate the protected journal and verify the manager drained all work. The operator supplies the decision. No exit code selects retry automatically. Coordinate the one-shot consumers before the seal if the retry must win. A committed failure or a released charge prevents transfer.

Save a protected `retry.json` on the linked headless SQLite queue. Set `ledgerIdentity` to the original `history` from `named-pins`. In `replacement` nest the complete replacement object above with `nextAttempt` on the same journal. Copy `unit`, `reportCount`, `exitCode` and `stderr` from the joined command seal to the top level. Keep counts and codes numeric. Reserve the higher attempt, new operation and fresh token exclusively before submitting.

An empty journal slot can already have an owner. The {bpref "postgres-evaluation-turnover"}[comparison] checks committed grants and pending proposals on this ledger, including other claimants. Coordinate identities with every other writer before and after transfer. Release preserves the historical claim on the attempt and token.

```
nix run .#hydra-scheduler -- retry-evaluation ./queue.json ./retry.json
```

`transferred` reports a fresh assignment. After a lost reply repeat the identical file. `recorded` reports a historical grant and does not recheck the attestation or imply current ownership. Continue the ordinary `execute-evaluations` sweep for Start and settlement. Automatic report registration can finish pages already accepted for the initial grant.

# Ad hoc build RPCs
%%%
tag := "local-build-ingress-deployment"
%%%

Run `nix run .#hydra-build-ingress -- ./ingress.json 127.0.0.1:50115` with the named queue and a trusted local client. The service accepts operator-approved derivations. The worker can stage signed inputs from a configured cache. Set `authority`, `history`, and `scope` for the named queue. Embed the scheduler configuration as `queue` and set `targets` to the approved builds, origin stores, and placements. Each approved build includes its input manifest digest. Preserve the registry, ledger, and scope across restarts.

:::table +header
* * Call
  * Contract
* * `BuildIngress.Submit`
  * Bind a scoped token to immutable work. Exact committed retry returns the same receipt and key. Changing the accepted build conflicts. Registration precedes capacity reservation.
* * `BuildIngress.Observe`
  * Recover by token and optional expected key. Report assignment, decision and charge separately. Failed inspection leaves the operation unconfirmed.
:::

Compare validated fields including optional presence. Equivalent protobuf encodings can differ. Rejection and exhaustion both leave an unused token unbound. A timeout calls for exact retry or observation at the same authority. Each reported charge concerns the checked assignment.

The {ref "external-realization-ingress"}[broader contract] includes staging and delivery. The service rejects a supplied destination. The operator can configure {ref "remote-managed-headless"}[managed remote execution and delivery] for an approved output with a known path. Check receiving evidence separately.
