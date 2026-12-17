import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"
set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Placement and scheduling inputs" =>
%%%
tag := "placement-inputs-deployment"
%%%

The {ref "reconciliation-deployment"}[queue] plans inline unless `remotePlanner` selects the {ref "remote-placement-deployment"}[reference service], {ref "highs-placement-deployment"}[HiGHS] or a compatible planner. The {ref "local-planner-deployment"}[local launcher] can supervise a separate planner.

{ref "placement-evidence-deployment"}[Scheduling inputs] rank eligible offers. {ref "scheduler-reports-deployment"}[Reports] separate placement from grants. {ref "worker-locality-deployment"}[Live probes] require {ref "queue-eligibility-deployment"}[worker eligibility].

# External placement and restarts
%%%
tag := "remote-placement-deployment"
%%%

For {bpref "remote-queue-placement"}[external placement], add `"remotePlanner": {"host":"127.0.0.1","port":50080,"timeoutMs":10000}` to `queue.json` and run `nix run .#hydra-scheduler -- 127.0.0.1:50080`. On Kubernetes, use a DNS name such as `planner.scheduling.svc.cluster.local` and point the Service at the listener on the Pod interface, for example `0.0.0.0:50080`. Use a trusted network. Replacements implement `packages/placement/implementations/grpc/HydraPlacementRpc/Grpc/scheduler.proto`.

Each fresh unary call resolves the configured name within its connection and reply deadline. The local queue shares one deadline across the calls in a sweep. The client can try another resolved address if the TCP connection fails. Once connected, a handshake or request failure ends that call. Replaying a committed grant uses the retained authority and assignment. A changed resolution can direct later calls to a different adviser.

`SchedulerPlannerResolution.lean` runs two HiGHS listeners behind one configured name. It replaces the resolver's answer while both listeners remain live and checks that a handler refusal or lost reply does not reach the second listener. The fixture supplies resolver outcomes directly. It passed in `checks.x86_64-linux.scheduler-highs` at [`a3597ed78`](https://github.com/ConnorBaker/hydra/commit/a3597ed784b04f9b7ff1369f4c40371b0a0f3ccc).

In the HiGHS case of `ManagedWarmWorkerService.lean`, the first scheduler commits a grant before a stale worker refuses to start. After HiGHS stops, a scheduler configured with an unavailable planner name starts the original dispatch on the admitted worker. The test compares the stored grant, assignment and charge and checks for a single launch. The {ref "completion-checklist"}[deployment checklist] still calls for exercising both fresh placement and replay across an address change behind one service name.

:::table +header
* * Limit
  * Default
  * Scope
* * `timeoutMs`
  * 10,000 ms
  * 1–60,000 ms across planner calls in one sweep
* * `requestBytes`, `replyBytes`
  * 256 KiB each
  * 1–4,194,304 bytes per direction at each endpoint
* * Top-level `plannerWindowBytes`
  * Smaller of 256 KiB and client request limit
  * Whole ready requests, up to the client request limit
:::

Set client {bpref "scheduler-payload-envelopes"}[payload limits] in `remotePlanner` and server limits with `--request-bytes N` and `--reply-bytes N`. Either endpoint can reject an exchange. The RPC deadline does not bound registry reads, grant transactions or local forecast reads. Reading a forecast between calls can exhaust the time left for comparison.

* *First call fails.* Fresh offers wait. `--once` fails. A continuous queue checks durable receipts and retries on later wakes.
* *Comparison fails.* Keep the first validated plan. The comparison reuses the {bpref "remote-planning-windows"}[window] and remaining time. Additional resources and charges must fit the window too.
* *Request exceeds the window.* Report it and leave it waiting. If no request fits, the scheduler skips the RPC. With {bpref "bounded-registration-pages"}[registration paging], oversized rows still count toward the considered prefix.
* *Cursor updates.* Without paging, the first valid reply per sweep triggers one attempt to advance the {bpref "durable-window-cursor"}[cursor], even if the plan is empty. A concurrent update can win the revision check. Keep the ledger and evaluation scopes across restarts. Later scans reconsider ready work if a process exited between consideration and grant.

## Upload a snapshot from a separate client

`nix run .#hydra-scheduler -- 127.0.0.1:50080 --upload-bytes 33554432` enables {bpref "native-placement-upload"}[positional upload] alongside `Plan`. Use `Hydra.Scheduler.Grpc.Upload.planBefore` or `scheduler_upload.proto`. The solver materializes one complete snapshot after close. The headless queue still plans windows independently and can choose differently.

* *Size.* Each header, complete request and individual selection must fit its RPC envelope. The upload limit bounds accumulated serialized input and stored result entries. `Hydra.Scheduler.Grpc.Upload.planWithReadBudgetBefore` sends the caller’s reply ceiling on Read, so a listener that supports the hint can return smaller pages. The caller enforces its ceiling with either listener. Generated stub callers construct `UploadRead`. Its first two fields match the earlier `UploadPosition` wire request.
* *Lifetime.* The server retains eight uploads by default. Route a handle to one process. Idle input or output can expire after one minute. Release earlier when finished.
* *Replay.* On the {bpref "placement-upload-lifetime"}[same retained handle], retry an exact `Append` only before sealing. An exact `Finish` retry returns unavailable during planning and replays the stored result or error after completion. Restart loses all sessions. A lost `Begin` reply can leave an active upload. Starting another requires a free slot.

# HiGHS placement service
%%%
tag := "highs-placement-deployment"
%%%

`nix run .#hydra-scheduler-highs -- 127.0.0.1:50080` serves the same protobuf interface using pinned HiGHS. Set `remotePlanner` to that address. The objective maximizes the number of ready requests that fit the snapshot.

* `--time-limit-ms` defaults to 1,000 ms on one solver thread. Budget another second for writing results before outer termination, plus transport time.
* `--request-bytes` and `--reply-bytes` independently bound messages. Match the queue limits.
* The {bpref "highs-snapshot-advice"}[adapter] logs the snapshot ID, reported termination and selection count when present. A report of `Optimal` does not certify a {bpref "maximum-cardinality-advice"}[maximum count]. Timeout can yield a checked incumbent or no advice. The queue retains reservation and dispatch.

# Choosing scheduling inputs
%%%
tag := "placement-evidence-deployment"
%%%

The queue fits evaluations and realizations against hard limits and outstanding charges. Configure at most one comparison field. Reject changes to request order or membership. The queue restores original charges and rechecks feasibility. Only the grant authority reserves capacity.

:::table +header
* * Queue field
  * Evidence
  * Comparison
* * None
  * Eligible offers and slot or resource demands
  * Hard limits only
* * `forecast`
  * {ref "prepared-forecast-deployment"}[Prepared grid]
  * Worker load by slot
* * `recordingForecast`
  * {ref "recording-forecast-deployment"}[Recording manifest]
  * Common metrics and fully covered slots
* * `localityForecast`
  * Supplied estimates
  * Missing NAR bytes
* * `workerLocality`
  * {ref "worker-locality-deployment"}[Store probes]
  * Missing NAR bytes by offer or receiving store
:::

Unusable comparisons preserve the first plan. A failed {ref "remote-placement-deployment"}[first remote call] leaves fresh offers waiting. A {ref "warm-pressure-deployment"}[pressure rule] can prewarm a standby independently. Current load alone cannot predict a new job’s demand. The queue has no built-in duration predictor.

Two counterexamples in `lean-tests/PhaseAdvice.lean` distinguish the objectives.

* *Average versus slot.* An evaluation and build each need `[1, 1, 1, 7]` cores. Rounded averages fit A, but the last slot needs 14 of 8 cores. The slot forecast moves the build to B with background `[7, 1, 1, 1]`.
* *Sum versus shared input.* In `overlap`, splitting jobs lowers the sum of estimates from 4144 to 4016 bytes while raising distinct missing bytes from 3120 to 4016.

## Use a prepared forecast file
%%%
tag := "prepared-forecast-deployment"
%%%

The `forecast` file adds dimensions to a second call to the same planner. Cover every alternative of each selected request.

:::table +header
* * Field
  * Contract
* * `resources`
  * Ordered rows of `name`, `limit` and predicted `held`
* * `offers`
  * `request` as `request/generation`, registered `alternative` and `charges` in resource order
* * `machine`
  * Include on each offer. Checked when present.
* * `kind`
  * Defaults to `realization`. Set `"kind":"evaluation"` explicitly before upgrading.
* * `snapshotId`
  * Optional nonblank parent `snapshot` from the planning event, without window or forecast suffix. IDs can repeat across restarts or processes.
* * `validUntilMs`
  * Requires an earlier `originMs`. Both are nonnegative Unix milliseconds. Origin alone sets no expiry.
:::

Upgrade scheduler and generator together. Omit unused fields. Explicit `null` and unknown kinds invalidate the file. For timed forecasts synchronize clocks. The scheduler samples Unix milliseconds before and after comparison and requires `originMs ≤ before ≤ after < validUntilMs`. Failed checks, including clock errors, preserve the first plan and report `phaseAdvice` as `unavailable` when enabled. Keep reusable forecasts current and queue-specific.

# Forecasts from evaluation and realization phases

The {bpref "phase-forecast-feed"}[feed] selects a unique profile by work kind and exact citation. In bare arrays, missing `kind` on a profile or offer defaults to `realization`. Explicit `null` and unknown kinds fail decoding. Upgrade all `hydra-phase-forecast` generators and regenerate evaluation forecasts. Older versions ignored `kind`.

`profiles.json` identifies the historical invocation and physical start. A forecast can target another invocation.

```
[
  {
    "kind": "evaluation",
    "citation": {
      "build": "meter-incarnation-9", "worker": "worker-a",
      "key": "ci-evaluation", "recordedAtMs": 1800000000000
    },
    "execution": {"authority":"ci-journal", "attempt":"17/0", "occurrence":"start-9"},
    "clock": "elapsed",
    "scope": {
      "provider": "local-meter", "identity": "group-9",
      "domain": "resourceGroup", "memoryBasis": "charged"
    },
    "points": [
      {"runningUsec":1000000, "cpuUsec":250000, "memoryBytes":1048576},
      {"runningUsec":1000000, "cpuUsec":750000, "memoryBytes":2097152}
    ]
  }
]
```

Save `forecast-config.json` beside `profiles.json`. Run `nix run .#hydra-phase-forecast -- forecast-config.json > forecast.json` there. Check `observed`, `issues` and charges before atomically replacing the queue’s `forecast` file.

```
{
  "profiles": "profiles.json",
  "history": "ci-executions",
  "grid": {
    "originMs": 1800000001000,
    "clock": "elapsed",
    "slotUsec": 1000000,
    "slots": 2,
    "series": [
      {"worker": "worker-a", "metric": "cpuMilli", "limit": 8000, "held": [1000, 1000],
       "measurement": {"domain": "resourceGroup"}},
      {"worker": "worker-a", "metric": "memoryBytes", "limit": 8589934592, "held": [0, 0],
       "measurement": {"domain": "resourceGroup", "memoryBasis": "charged"}}
    ]
  },
  "offers": [
    {
      "request": "18/0",
      "kind": "evaluation",
      "alternative": "worker-a",
      "assumeFinished": false,
      "profile": {
        "build": "meter-incarnation-9", "worker": "worker-a",
        "key": "ci-evaluation", "recordedAtMs": 1800000000000
      }
    }
  ]
}
```

The result is `[250,750,1048576,2097152]` in series order, two slots each. For a two-second validity interval add `"snapshotId":"1/0/0"` and `"validUntilMs":1800000003000` beside `history`. Replace example identifiers and times for deployment. The generator copies `grid.originMs` to top-level `originMs`.

:::table +header
* * Input
  * Meaning and constraints
* * `offers`
  * Registered alternative ID and exact build, key, worker and timestamp. Each kind needs its own profile. Duplicate kind and citation make lookup ambiguous.
* * `points`
  * `runningUsec` duration on the declared clock. `cpuUsec` measures interval consumption. `runnableMilli` and `memoryBytes` are samples. Zero is observed. `null` is unknown.
* * Measurement
  * Retain `execution`, `citation`, nonempty provider and scope identity. Match clock, population and memory basis, such as `charged` or `physicalFootprint`.
* * Grid
  * `grid.originMs` is the planning observation in Unix milliseconds. Express `held` and `limit` on the series basis. Missing held load (`null`) disables bare-profile and archive advice.
* * `assumeFinished`
  * Beyond the recorded span `false` leaves demand unknown and `true` predicts zero.
:::

Refresh on changes to offers or background load. The queue checks actual grants separately.

* *Evaluation.* Use {ref "managed-evaluation-telemetry"}[managed Iets telemetry] or attach {bpref "evaluation-phase-source"}[`Hydra.Evaluator.PhaseTelemetry.source`] to `Hydra.Usage.PhaseSampler.collect`. Bind the meter to the journal authority, invocation, attempt, physical start, incarnation, population and clock. Totals, peaks and report times cannot reconstruct intervals.
* *Realization.* Append bare `hydra-phase-collect` profiles without `--recording`. Set `"kind":"realization"` on matching offers.
* *[Tribuchet archive](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/hub/record.rs#L61-L74).* Realizations only. Replace `profiles` with `database` and use the `running` clock. The archive omits measurement scope. Declare independently known population and memory basis per offer in `archiveMeasurement` using the series `measurement` shape. The importer records a caller assumption.

# Align a late recording with a proposed start
%%%
tag := "aligned-recordings-deployment"
%%%

`evaluation.json` contains one intact recording from {ref "managed-evaluation-telemetry"}[managed Iets telemetry] or an equivalent provider.

```
{
  "unit": "example.service", "reference": "postSpawn",
  "offsetUsec": 150000, "stopped": "sampleLimit",
  "profile": {
    "kind": "evaluation", "clock": "elapsed",
    "citation": {"build":"meter-9", "worker":"worker-a",
                 "key":"ci-evaluation", "recordedAtMs":1700000000000},
    "execution": {"authority":"ci-journal", "attempt":"17/0", "occurrence":"start-9"},
    "scope": {"provider":"local-meter", "identity":"group-9",
              "domain":"resourceGroup", "memoryBasis":"charged"},
    "points": [
      {"runningUsec":1000000, "cpuUsec":250000, "memoryBytes":1048576},
      {"runningUsec":1000000, "cpuUsec":750000, "memoryBytes":2097152}
    ]
  }
}
```

`aligned.json` in the same directory describes the proposed placement.

```
{
  "history": "ci-executions", "recordings": ["evaluation.json"],
  "cutMs": 1700000000500, "snapshotId": "1/0/0", "validUntilMs": 1700000003000,
  "grid": {
    "originMs": 1700000001000, "clock": "elapsed", "slotUsec": 1000000, "slots": 2,
    "series": [
      {"worker":"worker-a", "metric":"cpuMilli", "limit":8000, "held":[1000,1000],
       "measurement":{"domain":"resourceGroup"}},
      {"worker":"worker-a", "metric":"memoryBytes", "limit":8589934592, "held":[0,0],
       "measurement":{"domain":"resourceGroup", "memoryBasis":"charged"}}
    ]
  },
  "offers": [{
    "request":"18/0", "alternative":"worker-a", "worker":"worker-a",
    "kind":"evaluation", "workKey":"ci-evaluation", "maxAgeMs":1000,
    "profile":{"build":"meter-9", "worker":"worker-a",
               "key":"ci-evaluation", "recordedAtMs":1700000000000},
    "execution":{"authority":"ci-journal", "attempt":"17/0", "occurrence":"start-9"},
    "reference":"postSpawn", "offsetUsec":100000
  }]
}
```

Run `nix run .#hydra-phase-forecast -- aligned.json > aligned-forecast.json` in that directory.

:::table +header
* * Constraint
  * Required evidence
* * Identity
  * Unique citation across files and kinds. Match execution, reference, target worker, work key and explicit kind.
* * Reference
  * `postSpawn` means the helper’s observation after spawn. `launch` requires delay measured from launch. `offsetUsec` predicts the reference time without scheduling it.
* * History
  * Recording ends by `cutMs ≤ grid.originMs`. At the cutoff `recordedAtMs` must be within `maxAgeMs`. Samples can be older. A later replay cannot prove file availability at the cutoff.
* * Coverage
  * Include every eligible alternative and worker-local `held` load by slot. Offers contribute zero elsewhere. Match population and memory basis.
* * Projection
  * Keep a metric and elapsed slot only with complete measurements and held load at every destination. An unmatched offer or empty intersection leaves no advice.
:::

Omit `assumeFinished`. No `stopped` value proves completion. Replace example times and snapshot before installing `forecast`. The cutoff alone sets no expiry. Parent, time, eligibility and capacity checks still apply.

Here `alignment` adds a predicted 100 ms to the 150 ms recording delay, giving `alignedUsec` of 250000. Slot zero has `issues` for both metrics. Both intervals overlap the fully covered second slot. Taking their larger `observed` values yields `[750,2097152]`. Rounded-up CPU averages in milli-threads and sampled charged bytes cannot bound intervening peaks.

# Compare placements with current worker load
%%%
tag := "recording-forecast-deployment"
%%%

In `queue.json`, `recordingForecast` names a protected {bpref "queue-recording-forecast"}[queue manifest]. Omit `forecast`, `localityForecast` and `workerLocality`. Adapt {ref "aligned-recordings-deployment"}[`aligned.json`] to the actual planning window.

* *Queue.* Add `domain`, `ledger` and `pool`. For a named queue use `hydra_resource_reserved`, the {ref "named-authority-deployment"}[history identity] and configured pool. In `queue.json` the same `ledger` key denotes a path.
* *Window.* Keep `history`, `recordings`, exact `snapshotId` and exclusive `validUntilMs`. For every `alternative` of each selected `request` add the first grant’s decimal strings `operation` and `claimant`, plus the exact `descriptor` including capacity binding.
* *Coverage.* Choose `"coverage":"complete"` to keep the first plan when any required slot is missing. Even a {bpref "recording-first-slot"}[one-microsecond delay] can exclude slot zero. Widening the slot leaves that gap. The default `"common"` can compare later fully covered slots if the remaining grid is nonempty. Preserve both offsets and leave missing readings unknown.
* *Time.* Fixed comparisons retain `grid` and `cutMs`. For a {bpref "metered-recording-cut"}[queue-time measurement] replace both with `baseline` below and omit `originMs` and all `held` values. Standalone `hydra-phase-forecast` requires a supplied grid.

```
"baseline": {
  "slotUsec":100000, "slots":4, "clock":"elapsed",
  "budgets":[{"worker":"worker-a", "metric":"cpuMilli", "limit":1000,
              "measurement":{"domain":"resourceGroup"}}],
  "bindings":[{
    "sample":"/run/hydra/worker-a.json", "maxAgeUsec":300000, "persistUsec":600000,
    "expected":{"worker":"worker-a", "clockId":"boot-a", "incarnation":"run-17",
                "scope":{"provider":"groups", "identity":"background-a",
                         "domain":"resourceGroup"}}
  }]
}
```

Publish one complete sample per binding. The example uses `/run/hydra/worker-a.json`.

```
{
  "meter":{"worker":"worker-a", "clockId":"boot-a", "incarnation":"run-17",
           "scope":{"provider":"groups", "identity":"background-a", "domain":"resourceGroup"}},
  "first":{"incarnation":"run-17", "clockUsec":1000000, "cpuUsec":100000},
  "last":{"incarnation":"run-17", "clockUsec":1100000, "cpuUsec":125000},
  "lastAtMs":1700000000400
}
```

The provider links the last elapsed reading to Unix `lastAtMs`, preserves counter continuity and counts competing work once. The queue reads recordings and samples before the cut.

Here 25000 µs of CPU over 100000 µs gives 250 milli-threads. At a cut 100 ms after the last reading, the first is 200 ms old and the final slot ends 500 ms after the last reading. The limits cover all four background slots. The recording starts 250 ms into the grid, so only the fourth slot (index 3) has full coverage. Rates can change. Missing or stale evidence can preserve the first plan.

# Collect a Linux realization profile

`nix run .#hydra-phase-collect -- collector.json > build-profiles.json` runs the {bpref "managed-realization-cgroup-telemetry"}[collector] separately on the worker host during an active managed build. It checks admission and systemd incarnation and stops at the interval count or source loss.

```
{
  "boundary": "/var/lib/hydra-worker/managed-execution",
  "request": "7",
  "generation": "1",
  "assignment": 4,
  "operation": "3",
  "claimant": "2",
  "descriptor": "the exact descriptor retained with the assigned grant",
  "worker": "worker-a",
  "workKey": "recipe-name",
  "intervals": 64,
  "intervalMs": 500
}
```

* *Input.* Exact local boundary and grant. Encode `request`, `generation`, `operation` and `claimant` as decimal strings and `assignment` as a number. The collector checks the descriptor locally and omits it from output.
* *Output.* `build-profiles.json` supplies native `elapsed` profiles to `hydra-phase-forecast` for the measured span. Available series are `cpuMilli` and `memoryBytes`. Runnable demand is unknown. Launch and settlement proceed independently.

For {ref "aligned-recordings-deployment"}[alignment], save a single recording only on success.

```
nix run .#hydra-phase-collect -- --recording ./collector.json > build-recording.tmp &&
  mv build-recording.tmp build-recording.json
```

`--recording` requires a fresh systemd invocation ID, a positive `ExecMainStartTimestampMonotonic` for that invocation, one unshifted monotonic clock shared with the manager and at least one complete interval. Failure yields no recording.

* `launch` is the managed service’s main process start, before Nix. Recorded `offsetUsec` measures delay to the first reading. Earlier demand stays unknown. Bare arrays lack this timing.
* Set `"recordings":["build-recording.json"]`, `"kind":"realization"` and `"reference":"launch"`. Copy citation and execution. Match worker and work key. Update cutoff and validity. Predict service start relative to grid origin while preserving the recorded delay.

For a {bpref "pinned-realization-recording"}[complete CPU window] on Linux, add a top-level `pin` to the recording configuration. Capture these values independently for the admitted build service and protect them across retries.

* Set `stat` to the absolute GNU stat executable. Copy `invocation` from systemd’s `InvocationID` and the number `launchUsec` from `ExecMainStartTimestampMonotonic`.
* Give `scope` the fields `provider` = `linux-cgroup-v2`, `domain` = `resourceGroup`, `memoryBasis` = `charged` and `identity` = `GROUP/@BOOT:DEVICE:INODE`. Use the relative `ControlGroup` without its leading slash, the Linux boot ID and the decimal device and inode from `stat -L -c %d:%i` on that cgroup directory.
* Reuse the original pin after listener replacement. Do not regenerate it from the current path on retry. With a pin, any lost CPU interval or changed start invalidates the recording. Missing memory remains unknown. Bare profile mode rejects the pin. Without a pin the path-based reader can combine different counters if the directory changes under the same invocation.

The {bpref "macos-realization-telemetry"}[macOS adapter] remains open. Independent profiles can use the same {bpref "phase-measurement-source"}[interface] by declaring process coverage, clock and memory basis. Mark unavailable quantities `null`.

# Choosing a worker by missing input bytes
%%%
tag := "worker-locality-deployment"
%%%

The {bpref "queue-worker-locality"}[live comparison] requires at least two eligible placements for the same realization.

:::table +header
* * Binding
  * Requirement
* * Routes
  * Match `realizationWorkers` with `realizationEligibility.workers`. Example claimants `"19"` at `127.0.0.1:50070` and `"20"` at `127.0.0.1:50071`.
* * `materialization`
  * Distinct placement IDs, workers and operations. Match profiles to dynamic `launchScopes` keys such as `"build"`.
* * Worker
  * Named authority, explicit claimant, logical `/nix/store` and one target across scopes. Static profiles supply no estimate.
* * `footprintScope`
  * Match each worker’s top-level value to its eligibility entry, e.g. `"store-a-1"` and `"store-b-1"`. Omission leaves both methods unregistered.
:::

A store identifier differs from ledger `scope`. Use at most 256 UTF-8 bytes without NUL and include a character outside space, tab, CR and LF. Rotate on replacement or restore. Protect the channel and route probes and execution to the same worker. Labels and digests cannot authenticate peers.

* *Direct `namedAuthority`, no cache.* Use a complete signed origin such as `local?root=/srv/hydra/origin` and distinct targets `local?root=/srv/hydra/a` and `local?root=/srv/hydra/b`. One stable store in both roles without separate metadata gives zero on success.
* *Direct, `derivationCache`.* Match origin and target on each `namedAuthority` worker. Supported selectors are `local`, `local?root=/absolute/path`, `daemon` and `daemon?real=/absolute/path`. Daemon advice requires a direct cache in every scope. Use an absolute URL without query, fragment, NUL or whitespace.
* *Managed.* Use `local`.

Before registration match selectors across selection, placements and scopes. Publish the evaluator’s derivation closure to each configured cache. Without a cache, replicate it to each origin. The scheduler’s `metadataStore` must agree on the derivation. It cannot compensate for missing source paths during estimation.

## Choose how to count shared paths

Set `"workerLocality":{"maxOffers":8,"timeoutMs":5000}` beside `realizationEligibility` on the named queue. Bounds are 1–256 offers and 1–60000 ms. Omission disables probing. Configuration fails on missing pins, competing comparisons, unknown keys in this field or invalid accounting.

:::table +header
* * `workerLocality.accounting`
  * Cost
* * `perOffer` (default)
  * Sum missing NAR bytes per job. Shared inputs can count twice.
* * `perStore`
  * Also require a decrease counting each path once per destination. Use distinct `footprintScope` pins and one claimant per independent store. The queue rejects duplicate pins but cannot detect store aliases.
:::

Upgrade every scheduler before setting `"workerLocality":{"maxOffers":8,"timeoutMs":5000,"accounting":"perStore"}`. Older versions may ignore `accounting`.

Each comparison starts with single-offer `Observe` calls. The same pin enables {bpref "worker-footprint-group"}[`ObserveGroup`] on compatible workers.

* One canonical `GroupRequest`, at most 32 KiB and 2–256 proposals in `batch.members`.
* One claimant, store scope and fresh 32-byte challenge. Require distinct `(request, generation)` pairs. Derivations may repeat. All proposals must resolve to one launch profile before metadata reads.
* One count and digest of the ordered request per reply. Reuse can admit an old zero. Restrict access because counts can disclose shared inputs.

## Check the proposed move and the grant

`nix run .#hydra-scheduler -- reconcile ./queue.json` compares eligible alternatives after validating the first plan.

1. Skip comparison for selections containing evaluations, no choice, more than `maxOffers` alternatives in total or an existing hard resource named `transferBytes`. Unknown required estimates preserve the first plan. Eligibility failures independently withhold placements or trigger replanning.
2. Under `perStore` a strict per-offer improvement triggers the {bpref "worker-locality-grouped"}[group check] for changed destinations in both plans. Keep one profile per destination. Reuse singleton scores. Groups require readings even for identical derivations.
3. Keep the first plan on group overflow, failed calls or no strict combined decrease. Older workers can still serve single offers. The {bpref "worker-locality-grouped-cost"}[whole-plan decrease] assumes accurate counts at distinct, stable stores. A subset winning grants can lose the saving. Registrations can change before launch.

:::table +header
* * Budget
  * Coverage
* * Shared monotonic deadline
  * Single probes, second plan and groups. Eligibility runs earlier.
* * Route `timeoutMs`
  * Defaults to 5000 ms and can shorten a call.
* * Worker query
  * Two seconds for 256 distinct paths at most, up to 16 source batches including roots and one local batch. Limit JSON to 1 MiB per command. Cleanup can take longer.
:::

Set `reportAuthority` for `phaseAdvice` in the {bpref "scheduler-admission-reporting"}[planning report]. Check grant receipts separately. `execute-realizations` follows the committed assignment. The worker stages and verifies inputs. Measure {ref "worker-locality-checks"}[input reuse] separately from {ref "warm-transfer-checks"}[cache traffic]. Metadata can cost more than an avoided archive.
