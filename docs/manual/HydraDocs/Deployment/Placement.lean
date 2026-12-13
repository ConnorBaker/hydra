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

Start with the {ref "reconciliation-deployment"}[queue configuration]. The inline planner needs no listener. To run a separate planner, choose the {ref "remote-placement-deployment"}[reference service] or {ref "highs-placement-deployment"}[HiGHS]. For a supervised local example see {ref "local-planner-deployment"}[the launcher settings].

To tune placement, compare the {ref "placement-evidence-deployment"}[available inputs] and inspect {ref "scheduler-reports-deployment"}[the decision and grant reports]. For live input estimates, first configure {ref "queue-eligibility-deployment"}[worker eligibility] and then {ref "worker-locality-deployment"}[the store probes].

# External placement and restarts
%%%
tag := "remote-placement-deployment"
%%%

For {bpref "remote-queue-placement"}[external placement], add `"remotePlanner": {"host":"127.0.0.1","port":50080,"timeoutMs":10000}` to `queue.json`. Use `forecast`, `recordingForecast`, `localityForecast` or `workerLocality` for the optional comparison. Run `nix run .#hydra-scheduler -- 127.0.0.1:50080` to serve the reference planner, or provide a service implementing `lean/Hydra/Scheduler/Grpc/scheduler.proto`. Use a numeric IPv4 address or `localhost` on a trusted network. The remote planner calls in one planning sweep share a deadline. The budget defaults to 10,000 milliseconds and supports 1 through 60,000 milliseconds. Registry reads and grant transactions have their own timing.

If the first remote call fails, fresh offers wait and `--once` exits with a failure. A continuing queue checks durable receipts and retries planning on subsequent wakes. If only the forecast comparison fails, the queue keeps the first validated plan. The comparison uses requests from the same window and the remaining time budget without advancing the scan again. Allow room within `plannerWindowBytes` for the additional resource dimensions and charges. An oversized comparison leaves the original plan available. The RPC deadline does not bound local forecast file reads.

The scheduler's {bpref "scheduler-payload-envelopes"}[application payload limits] default to 256 KiB on each endpoint. Use `--request-bytes N` and `--reply-bytes N` on the server. Use optional `requestBytes` and `replyBytes` in `remotePlanner` for the client. Each accepts a positive byte count up to 4,194,304. A client's larger request can reach and be refused by a smaller server. A smaller client reply limit can refuse a reply the server permitted. The queue discards the refused exchange. A refused comparison leaves the first validated plan available.

The external route sends a {bpref "remote-planning-windows"}[window] of whole ready requests. Independently tune it with the top-level `plannerWindowBytes` field up to the client request limit. Its default is the smaller of 256 KiB and that request limit. Individually oversized requests are reported and stay waiting. Keep the ledger and the configured set of evaluation scopes to resume the {bpref "durable-window-cursor"}[scan] across repeated `--once` invocations. A valid empty plan advances the cursor. Later wraps reconsider still-ready requests when a process exits after recording consideration and before granting work.

## Upload a snapshot from a separate client

To enable {bpref "native-placement-upload"}[positional snapshot upload] on the reference service, run `nix run .#hydra-scheduler -- 127.0.0.1:50080 --upload-bytes 33554432`. Use `Hydra.Scheduler.Grpc.Upload.planBefore` from Lean or the messages in `scheduler_upload.proto`. The server supports the existing `Plan` RPC at the same address. The headless queue still uses independently planned windows, which can lead to different placements from one complete snapshot.

The upload uses the request and reply limits for each RPC. Its header, each complete request, and each individual selection must fit the corresponding message envelope. The server retains at most eight uploads in memory by default and checks the explicit byte limit per upload against the accumulated serialized input and the stored result entries. A solver materializes the complete observation after close. Route every call for a handle to the same server process. Idle input or output can expire after one minute and callers can release it earlier. A process restart loses the session. Calls that may have lost a Begin reply can start a fresh upload, while a retained handle supports exact append and finish replay.

# HiGHS placement service
%%%
tag := "highs-placement-deployment"
%%%

Run `nix run .#hydra-scheduler-highs -- 127.0.0.1:50080` and configure that address as the queue's `remotePlanner`. The service uses the pinned HiGHS executable and the same scheduler protobuf protocol. It seeks to place the most ready requests whose offered charges fit the supplied snapshot. Set `--time-limit-ms` to change the default 1,000 ms solve budget. The process has one solver thread and a one-second allowance to write its result before an outer timeout sends a termination signal. Set the caller's deadline with room for transport and this process budget.

The `--request-bytes` and `--reply-bytes` flags set the planner's application envelope independently of the solve budget. Use matching limits on the calling queue.

The {bpref "highs-snapshot-advice"}[adapter] records the correlated snapshot, termination reason, and checked selection count in its service log. A time limit can either supply checked advice or report the absence of an incumbent. The queue owns reservation and dispatch.

# Choosing scheduling inputs
%%%
tag := "placement-evidence-deployment"
%%%

For evaluations and realizations, the queue first plans against hard limits and outstanding charges. An optional comparison may change the placement of the same ordered requests. The queue restores the original charges and checks the resulting plan against the hard limits. Only the grant authority reserves capacity.

:::table +header
* * Available evidence
  * What to configure
  * What it can change
* * No measurements
  * Declare eligible offers and slot or resource demands.
  * The planner can fit a batch within the declared limits.
* * Total build times only
  * Keep the hard plan unless you supply a separate estimate.
  * The queue has no built-in duration predictor. Elapsed time alone cannot locate CPU bursts.
* * Current load only
  * A fresh CPU interval on a charged source can trigger a {ref "warm-pressure-deployment"}[warm pool pressure rule].
  * A standby can start before it receives a grant. The reading alone supplies no estimate for a new job.
* * Comparable traces and background load
  * Set `recordingForecast` for {ref "recording-forecast-deployment"}[a queue recording manifest] or `forecast` for a {ref "prepared-forecast-deployment"}[prepared grid].
  * Compare placements by worker and time slot. Aligned recordings keep only metrics and slots with complete coverage across alternatives.
* * Input locality
  * Supply `localityForecast` or {ref "worker-locality-deployment"}[probe workers] with `workerLocality`.
  * Compare estimated missing NAR bytes. With `workerLocality.accounting` set to `perStore`, a move must also reduce the estimate counting each path once per receiving store. This assumes stable inventories and one claimant per independent store.
:::

Choose at most one of the four comparison inputs. If a comparison lacks usable data, the queue keeps its validated first plan. If the {ref "remote-placement-deployment"}[first remote call fails], fresh offers wait. Inspect the {ref "scheduler-reports-deployment"}[planning and admission events] separately. The pressure rule runs in the scaler independently of placement.

In `lean-tests/PhaseAdvice.lean`, an evaluation and a build each need `[1, 1, 1, 7]` cores across four slots. Rounded averages fit both on A, but the last slot needs 14 cores against a budget of 8. The slot forecast moves the build to B, whose background use is `[7, 1, 1, 1]`.

The same test’s `overlap` example lowers the sum of individual estimates from 4144 to 4016 bytes. With one shared input missing, splitting the jobs across stores instead raises distinct missing bytes from 3120 to 4016.

## Use a prepared forecast file
%%%
tag := "prepared-forecast-deployment"
%%%

The optional `forecast` file supplies `resources` with `name`, `limit`, and predicted `held` values. Each row in `offers` associates a `request` in `request/generation` format and an `alternative` with a `charges` vector in resource order. Include the destination `machine` and the work `kind` on every row. The queue checks the machine when supplied. An omitted kind now defaults to `realization`. Update hand-written evaluation rows to include `"kind":"evaluation"` before upgrading the queue. An explicit `null` or unknown kind makes the file unusable.

Supply estimates for every alternative of every selected request. The second call uses the same planner with the forecast dimensions added. A proposal that changes the selected requests or their order leaves the first plan in effect.

Upgrade both scheduler and generator before relying on these optional top-level forecast fields.

* `snapshotId` must exactly match the parent snapshot used for hard placement. Supply the nonblank identifier without the RPC window or forecast suffix. The planning event records it as `snapshot`. Identifiers can repeat across processes and restarts.
* `validUntilMs` requires an earlier `originMs`. Supply both as nonnegative integer Unix milliseconds. The queue checks its wall clock before the comparison call and after the reply. Both readings must be at or after `originMs` and strictly before `validUntilMs`. Keep the producer and scheduler clocks synchronized.

Failed checks, including clock errors for timed forecasts, keep the first plan and yield `phaseAdvice` of `unavailable` when reported. Omit unused fields instead of supplying `null`. An origin alone sets no expiry. Operators must keep reusable forecasts current and scoped to the intended queue.

# Forecasts from evaluation and realization phases

Upgrade every `hydra-phase-forecast` generator before supplying evaluation profiles. Older generators ignore `kind` and can label evaluation measurements as realization demand. Regenerate any affected forecasts. The current {bpref "phase-forecast-feed"}[feed] matches a native profile by its work kind and exact citation. For the bare profile array below, omitting `kind` in a profile or configuration offer means `realization`. An explicit `null` or unknown kind fails decoding.

For example, save this evaluation prefix as `profiles.json`. The historical invocation and its physical start identify the measurement. The request to be placed can be a different invocation.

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

Save the following settings as `forecast-config.json`. Run `nix run .#hydra-phase-forecast -- forecast-config.json > forecast.json` from the directory containing both files. Inspect `observed` and `issues` alongside the charge vectors, then install the generated file at the queue's configured `forecast` path. Replace the file atomically when refreshing a running queue.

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

The example produces `[250,750,1048576,2097152]` in series order, with two slots per series. To include builds, add bare build profiles from `hydra-phase-collect` without `--recording` to this `profiles.json` array. Add the corresponding offers with `"kind":"realization"`. Each kind needs its own recording even when the citations coincide. Multiple recordings with the same kind and citation make that lookup ambiguous.

To illustrate both checks over two seconds, add `"snapshotId":"1/0/0"` and `"validUntilMs":1800000003000` beside `history` in `forecast-config.json`. Substitute the intended parent identifier and actual times before deployment. Supply the start time only in `grid.originMs`. The generator copies it to the forecast's top-level `originMs`, even for historical examples.

Alongside {ref "managed-evaluation-telemetry"}[managed Iets telemetry], a Lean integration can attach the {bpref "evaluation-phase-source"}[evaluation source] with `Hydra.Evaluator.PhaseTelemetry.source` and call `Hydra.Usage.PhaseSampler.collect`. The provider identifies the journal authority, invocation and attempt number, physical start, meter incarnation, measured population and clock. It must keep the meter attached to that occurrence. A final CPU total, a memory peak or the time of a discovery report cannot reconstruct them.

Each point supplies its interval length `runningUsec` in the declared clock. Optional readings include CPU consumed during that interval in `cpuUsec`, sampled runnable demand in `runnableMilli`, and sampled memory in `memoryBytes`. Use `null` for an unknown reading. A numeric zero is an observed reading. The producer supplies a nonempty provider name and scope identity. Keep the recording's `execution` and `citation` with the samples.

The Tribuchet archive supplies realization profiles only. To import one, provide `database` in place of `profiles`, choose the `running` clock for the grid, and record `archiveMeasurement` on each offer whose historical population and memory basis are independently known. The declaration has the same shape as a series's `measurement`. The importer records it as a caller assumption because the archive omitted measurement scope. [Optional archive format](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/hub/record.rs#L61-L74)

Use the exact alternative ID from the work's registered placements and the exact build, key, worker, and recording timestamp from the retained profile. Set `grid.originMs` to the planning observation's Unix milliseconds. Each `held` array and its `limit` use the series' measurement basis on the grid's clock. The clock and measurement population must match the profile, and a memory series additionally needs a matching basis such as `charged` or `physicalFootprint`. Use `null` for an unavailable held value. In the bare profile and archive modes, missing held load disables the generated advice. With `assumeFinished` set to `false`, a slot past the tracked duration remains unavailable. The `true` setting forecasts zero charge beyond the tracked span as an explicit prediction. Recompute the file when the aligned baseline or proposed offers change. The native placement path checks original grants separately.

# Align a late recording with a proposed start
%%%
tag := "aligned-recordings-deployment"
%%%

Save this illustrative evaluation recording as `evaluation.json`. In production, use an intact file from {ref "managed-evaluation-telemetry"}[managed Iets telemetry] or an equivalent provider. Supply one file per recording.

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

Save the proposed placement as `aligned.json` in the same directory.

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

From that directory, run `nix run .#hydra-phase-forecast -- aligned.json > aligned-forecast.json`. Inspect `alignment`, `observed` and the resulting resources. Expect `issues` for both metrics in slot zero. The proposed helper timestamp falls 100 ms after the grid origin. The first reading follows that timestamp by another 150 ms, so `alignedUsec` is 250000. Only the second one-second slot is fully covered. Both measured intervals overlap it. Taking the larger observed value per metric yields `[750,2097152]`. CPU values are interval averages rounded up to milli-threads. Memory values are sampled charged bytes. Neither bounds peaks between samples.

* Use a unique citation across all recording files, even across kinds. Match the historical execution and reference exactly. The target worker, work key and explicit kind must agree with the recording. Use `postSpawn` for the helper's observation after spawn. Use `launch` only for a provider measuring delay from launch itself. The offer's offset predicts when that reference will occur. It does not schedule a start.
* Choose a history cutoff `cutMs` no later than `grid.originMs`. The recording must end at or before the cutoff and be at most `maxAgeMs` old then. That limit applies to `recordedAtMs`, so individual samples can be older. The generator can read files later for replay. Its acquisition timestamp cannot establish which files were available at the cutoff. Retain that evidence separately.
* Supply every eligible alternative. Estimate other work's load in each slot with `held`. Use worker-local resources only, since an offer contributes zero on other workers. Match the measured population and, for memory, accounting basis.
* The generator keeps a metric and elapsed slot only when every destination has known held load and full measurements for its offers. A missing reading drops that metric and slot everywhere. One unmatched offer or no common measurements leaves no advice. No `stopped` value proves completion. Omit `assumeFinished` in this mode.
* Before installing the file as `forecast`, replace the example snapshot and times. The queue checks the exact parent `snapshotId` and the interval from `originMs` inclusive to `validUntilMs` exclusive before and after comparison. The cutoff alone imposes no expiry. Original placement eligibility and capacity checks still apply.

# Compare placements with current worker load
%%%
tag := "recording-forecast-deployment"
%%%

For {bpref "queue-recording-forecast"}[recordings bound to a queue], set `recordingForecast` in `queue.json` to the path of a protected manifest. Omit `forecast`, `localityForecast` and `workerLocality`. Start with {ref "aligned-recordings-deployment"}[`aligned.json`] and update its times, recordings and offers for the actual planning window.

* Add `domain`, `ledger` and `pool` at the top level. For the named queue, supply `hydra_resource_reserved`, the {ref "named-authority-deployment"}[history identity] of the ledger and the configured pool. Here `ledger` is the identity string, even though `queue.json` uses that field for a path.
* Keep `history`, `recordings`, the exact `snapshotId` and the exclusive deadline `validUntilMs`. For each `request` and `alternative`, add the first grant's `operation` and `claimant` as decimal strings and its exact `descriptor` including any capacity binding. Cover all alternatives of the selected requests.

Keep `grid` and `cutMs` for a fixed comparison. To measure background work at the {bpref "metered-recording-cut"}[queue's decision cut], replace both fields with the following fragment. Omit `originMs` and all `held` values. This mode is available only through the queue. The standalone `hydra-phase-forecast` command requires a supplied grid.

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

Publish one complete sample file per binding. For example, save this pair in `/run/hydra/worker-a.json` for the illustrative recording.

```
{
  "meter":{"worker":"worker-a", "clockId":"boot-a", "incarnation":"run-17",
           "scope":{"provider":"groups", "identity":"background-a", "domain":"resourceGroup"}},
  "first":{"incarnation":"run-17", "clockUsec":1000000, "cpuUsec":100000},
  "last":{"incarnation":"run-17", "clockUsec":1100000, "cpuUsec":125000},
  "lastAtMs":1700000000400
}
```

The provider ties the last elapsed reading to Unix milliseconds in `lastAtMs`. It must preserve counter continuity and cover competing work without double counting it. Here 25000 µs of cumulative CPU increase over 100000 µs gives 250 milli-threads. The queue reads recordings and samples before taking its cut. If the cut follows the last reading by 100 ms, the first reading is 200 ms old and the final slot ends 500 ms after the last reading. Both fit the configured limits. The background estimate covers all four slots. The aligned recording starts 250 ms into the grid, so only the fourth slot has full coverage for comparison. The rate could still change. Missing or stale data can leave the first plan unchanged. Only the ledger grants capacity.

# Collect a Linux realization profile

On the worker host, run `nix run .#hydra-phase-collect -- collector.json > build-profiles.json` while the admitted managed build unit is active. Run the observer in a separate shell or service. The {bpref "managed-realization-cgroup-telemetry"}[collector] checks the exact admission and the current systemd incarnation. It stops sampling when its configured interval count is reached or the source becomes unavailable.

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

Use the exact worker boundary directory and grant fields from the trusted local deployment. Encode `request`, `generation`, `operation` and `claimant` as decimal strings. Supply `assignment` as a JSON number. The descriptor is checked locally and omitted from the profile. `build-profiles.json` is a native profile file for `hydra-phase-forecast`. Its profile is marked `elapsed` and covers only the measured span. Use `cpuMilli` and `memoryBytes` series for this observer. The source supplies no runnable demand reading. The packaged worker launches and settles independently of this optional observer.

For {ref "aligned-recordings-deployment"}[aligned forecasts], collect a single recording with the same configuration. Save it only on success.

```
nix run .#hydra-phase-collect -- --recording ./collector.json > build-recording.tmp &&
  mv build-recording.tmp build-recording.json
```

This mode requires a positive `ExecMainStartTimestampMonotonic` for the same systemd invocation and at least one complete interval. Each launch needs a fresh invocation ID. The collector and service manager must share one unshifted monotonic clock. A failed collection supplies no recording. The `launch` reference is the start of the managed service's main process. This helper starts before Nix runs the build. Its `offsetUsec` measures the delay to the first reading on the same host clock. A late first reading leaves the earlier demand unknown.

In the aligned example, set `"recordings":["build-recording.json"]`. Use `"kind":"realization"` and `"reference":"launch"` on the offer. Copy the citation and execution from the recording. Match the worker and work key to the proposed placement. Set the cut and validity interval for the new decision, and predict the service start relative to the grid origin. Leave the recorded delay in the file. A bare profile array lacks this timing evidence.

On macOS, a future provider can supply the same {bpref "phase-measurement-source"}[measurement interface] and native profile. A provider declares which processes it covers, which clock its intervals use, and how its memory gauge is measured. An unavailable quantity stays `null`. Hydra's {bpref "macos-realization-telemetry"}[macOS adapter] remains open. A separately supplied profile can already be projected without running the Linux observer.

# Choosing a worker by missing input bytes
%%%
tag := "worker-locality-deployment"
%%%

For the {bpref "queue-worker-locality"}[live comparison], provision at least two eligible placements of the same realization. For example, add claimant `"20"` at `127.0.0.1:50071` beside `"19"` at `127.0.0.1:50070` in both `realizationWorkers` and `realizationEligibility.workers`. Give the selection in `materialization` a second placement with a distinct ID, worker and operation. Match each placement’s profile to its launch scope key, for example `"build"` on both workers.

For direct workers without a cache, use a complete signed origin such as `local?root=/srv/hydra/origin` and separate targets such as `local?root=/srv/hydra/a` and `local?root=/srv/hydra/b`. Update the store selectors in the selection, placements and matching launch scopes before registration. Without a separate metadata source, using the same local store for origin and target gives zero on every successful observation of a stable store. Replicate the evaluator’s derivation closure to each origin. A missing source path makes the estimate unavailable even if the scheduler can read the derivation from its separate `metadataStore`. These sources must agree on the derivation.

Set `footprintScope` at the top level of each worker configuration and on its entry in `realizationEligibility.workers`. For example, use `"store-a-1"` on claimant `"19"` and `"store-b-1"` on claimant `"20"`. Use at most 256 UTF-8 bytes without NUL and include a character other than space, tab, carriage return or line feed. Rotate the identifier on store replacement or restore. This identifies the target store separately from the ledger’s `scope`. Protect the channel and route probes and execution to the same worker. A matching label or digest cannot authenticate a peer.

Use a named worker with an explicit claimant and dynamic `launchScopes` in `/nix/store`. All scopes on that worker must use one target. A direct `namedAuthority` worker without a cache may compare separate local origins and targets. Managed workers still use `local`. A direct `namedAuthority` worker with `derivationCache` uses identical origin and target selectors. It can select `local`, `local?root=/absolute/path`, `daemon` or `daemon?real=/absolute/path`. Daemon advice requires a provisioned direct cache in every scope. Use an absolute cache URL with no query, fragment, embedded NUL or whitespace. Static profiles supply no estimates. Omit `footprintScope` to leave both methods unregistered.

## Choose how to count shared paths

Add `"workerLocality":{"maxOffers":8,"timeoutMs":5000}` beside `realizationEligibility` on the named queue. Use 1 to 256 offers and 1 to 60000 milliseconds. The default `perOffer` comparison adds missing bytes for each job separately. A shared input can count twice at one destination. Omit `workerLocality` to disable probing. Missing pins, another comparison, unexpected keys inside `workerLocality` or an invalid accounting mode are configuration errors.

For workloads with shared inputs, upgrade every queue scheduler before enabling `perStore`. Older schedulers can silently ignore `accounting`. Use a distinct `footprintScope` per claimant, each naming a different receiving store. The queue rejects duplicate pins. Two different labels can still alias one physical store. Replace the entire field with `"workerLocality":{"maxOffers":8,"timeoutMs":5000,"accounting":"perStore"}` after checking the routes.

The queue starts each live comparison with single-offer `Observe` calls. The same `footprintScope` pin enables {bpref "worker-footprint-group"}[`ObserveGroup`] on a compatible worker.

Send one canonical `GroupRequest` of at most 32 KiB with 2 to 256 proposals in `batch.members`. Use one claimant, store scope and fresh 32-byte challenge throughout. Each `(request, generation)` pair must be distinct. Different proposals may name the same derivation. All must resolve to one launch profile before metadata reads begin. The reply carries one count and the digest of the ordered request. If a required group exceeds either limit, the scheduler keeps its first placement. The limits apply only to the comparison. Reusing the same request can admit an old zero. Restrict access since comparing counts can reveal shared inputs.

## Check the proposed move and the grant

Run `nix run .#hydra-scheduler -- reconcile ./queue.json`. After the first validated placement the scheduler probes the eligible alternatives for the selected requests. The queue skips comparison if that selection includes an evaluation, there is no choice, the alternatives exceed `maxOffers` in total or a hard resource already uses the name `transferBytes`. An unknown estimate for any required offer leaves the first plan in place. Independently, failed eligibility checks can withhold a placement or cause replanning.

With `perStore`, only a proposed change that strictly lowers the per-offer sum triggers the {bpref "worker-locality-grouped"}[additional check]. It compares both plans at the destinations whose groups changed. A singleton reuses its score. Two or more jobs need a group reading, even for identical derivations. Keep one launch profile per destination across both plans. Older workers can serve single offers. If a required group call fails or the combined sum does not strictly decrease, the queue keeps the first placement.

The {bpref "worker-locality-grouped-cost"}[whole-plan decrease] requires accurate totals from distinct, stable stores. A saving for the full proposal need not hold for the subset that wins grants. Registrations can also change before launch.

The shared monotonic deadline includes the single offers, second plan and any group probes. Prior eligibility checks are separate. A worker route’s `timeoutMs` can shorten its call and defaults to 5000. Each query shares one two-second budget across up to 256 distinct paths in at most 16 source batches including all roots and one local batch, with at most 1 MiB of JSON per command. These bounds govern acceptance. Cleanup can take longer.

Configure `reportAuthority` to check `phaseAdvice` in the {bpref "scheduler-admission-reporting"}[planning report], then inspect the independent grant receipts. The `execute-realizations` consumer follows the committed assignment. Staging and verification remain the worker’s responsibility. Test {ref "worker-locality-checks"}[input reuse] and measure {ref "warm-transfer-checks"}[cache responses] separately. Extra metadata can outweigh an avoided archive.
