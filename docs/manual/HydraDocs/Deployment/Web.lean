import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Web UI and Lean control plane" =>
%%%
tag := "lean-web-deployment"
%%%

:::table +header
* * Role
  * Responsibility
* * Perl site
  * Submit jobset triggers and display gateway observations.
* * `hydra-direct-gateway` or `hydra-web-gateway`
  * Bind requests to jobsets and track {bpref "job-membership"}[selected outputs].
* * Scheduler
  * Admit {bpref "report-materialization-contract"}[reported work] under {bpref "durable-queue-admission"}[current capacity and eligibility].
* * Worker
  * Realize an output. Check {bpref "recover-committed-completion"}[completion] and {bpref "resolved-store-observation"}[destination availability] separately.
:::

The {ref "local-hydra-deployment"}[supervisor] can bundle these roles. Match {ref "candidate-nix-backends"}[backends] to {ref "host-capability-deployment"}[host capabilities].

# Running the web app

Restrict the web and gateway listeners to authorized callers. The local site requires no login.

For a locked local flake exporting `hydraJobs.ci.job`, set `source` in `jobsets.json`.

```
{
  "jobsets": [
    {
      "project": "example",
      "name": "main",
      "enabled": true,
      "source": "path:/absolute/path/to/flake#hydraJobs",
      "evaluationArgs": ["--workers", "1", "--eval-store", "daemon", "--force-recurse", "--flake"],
      "selections": [{ "name": ["ci", "job"], "output": "out" }]
    }
  ]
}
```

```
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix run .#hydra-web -- ./jobsets.json
```

:::table +header
* * Local setting
  * Default and override
* * Listeners
  * IPv4 loopback. Optional web and gateway ports follow the file argument. Defaults are 3000 and 8089.
* * Web state
  * `HYDRA_WEB_STATE_DIR` selects the local directory.
* * Tools
  * The launcher supplies pinned Iets and Nix defaults. For local evaluation, an explicit `tools.iets` must be an absolute path to a compatible executable. It overrides the bundled evaluator. With no worker pool, `tools.store` selects the store for reading and realizing derivations. Default `daemon`.
:::

Open [example/main](http://127.0.0.1:3000/jobset/example/main) and choose *Evaluate jobset*. Refresh for evaluation, build status and store paths.

## Check progress

*Projects* lists each jobset’s latest run, including disabled jobsets. *Registered* means the service supplied a run number without a progress report. Follow the run link when available.

In the *Status* menu, *Jobset status* distinguishes *No run* from *Unavailable*. *Queue* shows pending and running evaluations and builds from each jobset’s latest run. *Running builds* excludes evaluations. Use *Latest builds* in the *Project* or *Jobset* menu to narrow the list.

*Queue summary* (`/queue-summary`) counts pending and running builds separately from evaluation. *Activity unavailable* differs from zero builds and *No run*. Earlier work can outlive an unconfirmed result. Queue age, priority order and per-system totals remain unknown.

Choose *Run history* or *Browse across runs* for {bpref "http-gateway-dispatch"}[work across jobsets]. Registrations appear in descending ID order. Filters apply to one page, so use *Older runs* when available even after an empty result. Progress can change between pages. If a page expires, reopen *Run history*.

Scheduled jobsets offer {bpref "web-named-queue"}[*Request restart as a new run*]. Use it with another protected evaluator already configured for the queue and its materialization policy. The gateway checks the selected run, excludes its journal and registers a new invocation. It keeps the old run, admitted work and capacity charges. Sufficient remaining capacity is required for the new run to start. Preserve the source contents and evaluation environment to reproduce the original revision.

The new run links to the original from its retained request, including after a refresh. Upgrade the gateway and catalog readers sharing the registry before accepting linked restarts. Older readers expect a Boolean trigger request and cannot read the new registration format.

In direct runs, *Running* means the gateway observed a start and still awaits a result. Scheduled work can be assigned while pending. Assignment alone cannot establish that execution began. A registry alone reports no progress.

Classic browser bookmarks `/queue`, `/evals` and `/all` open *Queue*, *Latest evaluations* and *Latest builds*. Builds can be unfinished. `/project/P/all` and `/jobset/P/J/all` keep their scope. `/jobset/P/J/evals` opens evaluation history. Use these links without query parameters for HTML only.

Use *Search* for a case-insensitive literal match on project and jobset names. For builds in the latest summaries, it also matches the displayed job, output or worker name. Each page reads fresh summaries and shows up to 50 matches. Results can move between pages.

From the *Status* menu, open any of these views. Each makes a {bpref "http-gateway-dispatch"}[separate request]. The runs can change between reads.

* *Latest steps* shows reported starts in order within each local build. Select the output to open *Build steps*. For remote registrations, follow the run link when available.
* *Machine status* distinguishes gateway tools from configured executors. For a direct worker pool, slots limit concurrent calls from this gateway and *In use* counts outstanding calls. The page groups {bpref "jobset-work-catalog"}[latest build statuses] by reported label across jobsets with progress data. The direct pool reports a label on successful realization. A remote registration alone supplies no counts. Labels can repeat across workers and cannot establish current health.
* *Queue Runner Status* shows the service mode, shared slot limits when available and counts from the latest run per jobset. Select a linked count to inspect the matching evaluations or builds. These counts cannot establish queue depth or free capacity.

## Inspect a build

Open a local run for *Observed run time* and *Observed evaluation time*. Select an output for *Observed build time*. Read *Elapsed* for the {bpref "http-gateway-dispatch"}[monotonic interval]. The UTC timestamps can move backwards. Evaluation can overlap builds, so adding these intervals can double count time. Unavailable timing differs from zero.

On *Build steps* or *Latest steps*, select a step number to inspect its subject, provider and duration when reported. Numbers follow start order within this build. A closed step can have an unknown outcome.

*Provider duration* (`elapsedMs`) comes from the provider. *Observed interval* (`observedElapsedMs`) measures the time between reading matching start and stop messages from the local Nix process’s stderr. Buffering can make this interval longer or shorter, even zero. Remote worker reports omit this interval.

Local build logs are off by default. Builder output can contain secrets. Enable logs only if everyone with access to the site or gateway may read them. Use a `daemon` or `local` store without `workers` or `remote`. Add `"localBuildLogs": true` at the top level of `jobsets.json`, restart and evaluate again.

When enabled, choose *View log* on the build’s *Summary* or on a *build* step. The gateway {bpref "http-gateway-dispatch"}[checks the recorded selection] and, for a step, its position and subject. The store can return a log from another attempt at the same derivation. Read the build or step status for its recorded outcome.

The viewer shows up to the last 64 KiB of UTF-8 text and marks truncation. An empty log is a successful read. The local reader handles one lookup at a time. A missing log, changed step, busy reader or store timeout can return a 404.

## Follow a job across runs

On *Jobs* or *Builds*, select a job name to open its {bpref "http-gateway-dispatch"}[history]. The page lists currently selected outputs above the outputs selected in each retained run. A page can contain only *Not selected* rows. Use *Next page* when available. For a reported build, select its linked output to inspect the build.

From the *Jobset* menu, choose *Evaluations* to browse up to 32 runs per page, oldest first. *Next page* keeps the first page’s {bpref "http-gateway-dispatch"}[upper bound]. To include newer runs, select *Restart history* or refresh the first page. If a page expires, reopen the history from the jobset.

Choose two different linked runs under *Base run* and *Compare with*, then select *Compare runs*. To compare across pages, use *Keep for comparison* to carry a run to the next page.

The Perl site reads the runs separately. It matches each selected output by job name segments and output name. `"a.b"` is one segment and `a.b` is two. *No build reported* means the run selected that output but has no build record for it. *Not selected* says nothing about whether the job exists. Equal source strings can resolve to different inputs.

## Trigger and shutdown behavior

* *Trigger.* The local gateway keeps runs in memory until restart. {bpref "standing-policy-reconciliation"}[Repeating a trigger] during an active run returns its ID. Restart recovery requires a durable binding to evaluation and work.
* *Success.* Selected builds can start on accepted reports. Evaluation and every selection must succeed. A missing selection fails the run. Proving absence requires coverage.
* *Unconfirmed.* If the gateway could not establish a build outcome, the worker might still be running. Triggering again after local observation ends can repeat work, even with the same token.
* *Shutdown.* TERM or INT stops admission. The local gateway terminates and waits for its evaluators. A remote gateway cancels local reconciliation. Outstanding calls and remote work can survive shutdown.

The {ref "check-browser-replay"}[`jobset-gateway` VM] checks three runs across two jobsets, including links to an older run and build. Launcher shutdown must stop the evaluator group and leave an independent evaluator running.

# Reconcile without the web process
%%%
tag := "headless-reconciliation"
%%%

For {bpref "remote-jobset-registration-recovery"}[separate controllers], set `"headlessReconciliation": true` inside `remote` before first use. For direct admission, run the following commands in separate terminals with the same gateway configuration. Omit `realizationPlanner`.

```
nix run .#hydra-web -- ./gateway.json
nix run .#hydra-web -- --reconcile ./gateway.json
```

The first process serves the site and gateway. It accepts triggers and reads results without waking a reconciler or scanning for work. The second revisits registered runs without opening a listener. It accepts no port arguments. Start additional reconcilers with the same command and configuration. The message `Hydra reconciliation started` signals that the process has started its polling task. Check progress through the gateway. With every reconciler stopped, a new trigger can be accepted and remain pending.

* Start with a fresh registry. For SQLite, use the same protected database path for processes on one host. For a fixed PostgreSQL writer, set `remote.registry.backend` to `postgres` and supply `remote.registry.postgres.service` and an absolute `serviceFile` naming the same fixed writer. Configure at least one jobset. Keep jobset scopes, evaluator authorities, profiles, store selectors, pools and slot limits identical across replicas. Preserve the journals and outstanding grants across restarts.
* For {bpref "remote-jobset-registration-recovery"}[routed PostgreSQL], follow the {ref "routed-realization-deployment"}[external PostgreSQL authority configuration] on the listener, all controllers and the worker. Set `remote.registry.postgresRoute` with its nested `postgres` authority and omit `remote.registry.postgres`. Use direct admission and omit `plannedRealization` and `notifications`. Choose fixed profiles for status only or the {bpref "web-native-worker-realization"}[managed evidenced worker] with both `dynamicScope` and `remote.realizationWorker.publication`. For the latter, omit worker profiles, use local launch stores under `/nix/store` and give every listener and controller access to the same protected receiving store and retention directory. Identical path names on independent hosts cannot establish that continuity. Provision the selected derivation at the controller and worker launch origins, including staging on a separate worker host when needed. Sharing a receiver does not supply those launch inputs. Keep the same route database, data cluster, scope and replicated history when changing the writer.
* Configure `remote.evaluator`, `remote.evaluationAdmission`, `remote.reservations` and a fixed worker endpoint. Use fixed profiles for status-only completion. For evidenced completion on SQLite or fixed PostgreSQL, configure the worker’s `dynamicScope`, omit its profiles, and use `remote.realizationWorker.publication` to retain outputs. Run the {ref "remote-evaluator-deployment"}[evaluator] and {ref "realization-worker-deployment"}[worker] separately. Match the worker ledger to the realization pool. Use durable launch permissions before replicating or restarting workers.
* Omit `workers`, `namedQueue`, `shards`, `shardReplayReports`, `triggerRegistry`, movable endpoints and gateway-level `remote.publication`. The launcher supplies the usual pinned tools. It skips web state and the Perl server for `--reconcile`.

TERM or INT stops local polling. Remote calls and work can survive. Restart a reconciler with the same configuration to revisit the retained history. With `remote.headlessReconciliation` absent or false, the gateway keeps its usual behavior. The registry rejects changing this mode after the first binding.

## Use a planner for native realization

For {bpref "remote-jobset-registration-recovery"}[planned admission] on SQLite or fixed PostgreSQL, set `"plannedRealization": true` inside `remote` alongside `headlessReconciliation` on every role before opening a fresh registry. Keep the web configuration free of planner endpoints. Copy it to `controller.json` and add the following top-level field only to that copy.

```
"realizationPlanner": {"host": "127.0.0.1", "port": 50080}
```

Run each command in a separate terminal. The following example places them on one host.

```
nix run .#hydra-scheduler -- 127.0.0.1:50080
nix run .#hydra-web -- ./gateway.json
nix run .#hydra-web -- --reconcile ./controller.json
```

Keep the UTF-8 encoding of `native-realization/` followed by the pool name within 16384 bytes. Use matching versions and one protected writer for every role. The registry binds the choice of admission policy. The planner proposes work for one configured worker. The selected proposal journal and reservation authority record proposals and control capacity. Losing the planner can delay new grants. Controllers can still recover earlier proposals and {bpref "remote-jobset-registration-recovery"}[retire existing grants]. Evaluation keeps its own admission pool.

# Running separate services locally
%%%
tag := "local-hydra-deployment"
%%%

From the checkout root, run `nix run .#hydra -- ./examples/local/deployment.json`. Omitting `#hydra` selects the same app. The supervisor resolves `gateway.json` beside the deployment file and starts the Perl site on port 3000 and the Lean gateway on 8089. The greeting configures no other services. To start an evaluator, a worker and scheduler processes as well, follow the {ref "local-scheduled-greeting"}[scheduled greeting].

:::table +header
* * App
  * Gateway
  * Other services the supervisor can start
* * `hydra` (default)
  * `hydra-web-gateway`
  * Configured evaluators, realization worker, planner and scheduler processes
* * `hydra-local-web`
  * `hydra-web-gateway`
  * None. The gateway can contact separate services.
* * `hydra-local-direct`
  * `hydra-direct-gateway`
  * None. Use gateway tools or a direct worker pool.
:::

All three use the same {bpref "jobset-web-gateway"}[local jobset service] for this file. *Evaluate jobset* starts Iets on demand. Once Iets reports `greeting`, the gateway can ask the Nix daemon to realize `out` while evaluation continues. These tools add no executor rows to *Machine status*. Nix can reuse an output or delegate a build. The gateway keeps runs in memory until restart and {bpref "standing-policy-reconciliation"}[reuses an active run] on a repeated trigger.

The direct gateway requires `jobsets`. Optional fields include `tools`, `workers` and `localBuildLogs`. Omit `realizationPlanner` or set it to `null`. Every other top-level field, including `remote`, is rejected. Store selectors can still point to remote Nix stores.

Nix selects the packaged executables before the launcher reads the deployment file. With Hydra as a flake input named `hydra`, use `hydra.lib.mkLocalHydra { inherit system; scheduler = true; }` to include the scheduler and reference planner. The other independent options are `evaluator` for one or more evaluator services, `worker` for a realization worker and `highsPlanner` for the HiGHS planner. All four default to false.

The full launcher packages all four options. With the following deployment, it waits for the evaluator and worker to pass gRPC health checks before starting the web app. The gateway dispatches work directly.

```
{
  "stateDirectory": "./hydra-state",
  "gateway": "./gateway.json",
  "evaluator": "./evaluator.json",
  "worker": "./worker.json"
}
```

:::table +header
* * Setting
  * Supervisor contract
* * Paths
  * Resolve role files against `deployment.json`. Lock the private state directory for the deployment lifetime. Preserve registry and journal paths across restarts.
* * Listeners
  * Use `127.0.0.1` and distinct ports. `webPort` defaults to 3000, `gatewayPort` to 8089.
* * Optional roles
  * `remote.evaluator` and `remote.realizationWorker` set bundled ports. Omit a role file to use the configured route. Use standalone {ref "remote-evaluator-deployment"}[evaluator] and {bpref "web-native-worker-realization"}[worker] profiles.
* * Gateway dispatch
  * Enable durable launches on the bundled worker. Share gateway SQLite, pool and slot limit.
* * Managed builds
  * On Linux the supervisor provisions the `managedNix` boundary directory. The launcher needs systemd service permissions.
* * Ordinary Nix
  * Omit `managedNix` and set `"allowUnsettledWorker": true`. A terminal result can leave capacity charged until whole-attempt settlement.
:::

Unexpected child exit stops the bundle. The supervisor retains process group identities through the final signal. The execution boundary owns managed units.

## Schedule the greeting with HiGHS
%%%
tag := "local-scheduled-greeting"
%%%

Use a trusted Linux checkout with flakes and daemon access. Restrict loopback access to trusted clients. This example trusts successful returns from Iets and the synchronous Nix built-in to cover all work. Use a daemon with no delegated work outliving either return.

```
nix run .#hydra -- ./examples/local-scheduled/deployment.json
```

The full launcher starts HiGHS, the evaluator and the worker on loopback ports 50113, 50111 and 50112. After gRPC health checks it starts the site and gateway on 3011 and 8111. Once the site is ready, three scheduler processes reconcile the named queue and dispatch evaluations and builds.

Open [local/hello](http://127.0.0.1:3011/jobset/local/hello), select *Evaluate jobset* and refresh. On *Builds*, select `out` for `greeting`. A worker report can identify `claimant 19` and the realization path.

:::table +header
* * Observation
  * What to check
* * Machine status
  * The evaluator route and {bpref "scheduled-evaluator-selection"}[scheduler worker routes]. Look for *Answered* beside claimant `19` when the {bpref "web-named-queue"}[worker check] succeeds.
* * Run history
  * This example enables `remote.readGrants` in `gateway.json`. Under *Scheduling*, expand *Claimant* to inspect a {bpref "scheduled-evaluator-selection"}[winning grant] when reported. A completed request can still hold a reservation.
* * Shared queue capacity
  * Open *Machine status* or *Queue Runner Status*. This example enables `remote.namedQueue.readCapacity` in `gateway.json` to sample {bpref "web-named-queue"}[pool charges]. Each page reads separately.
* * Scheduler stdout
  * Planning events for `local-scheduled` report `held` and `limit` before admission for that batch. Both `eval` and `build` have one slot. A short charge can fall between observations.
:::

The example sets `readProposals` in `deployment.json`. It defaults to false and requires the bundled named scheduler and `remote.readGrants`. Under *Scheduling*, expand *Position* to compare {bpref "web-named-queue"}[matching proposals] in the same batch and view. Positions count only the rows shown. The launcher supplies a fresh private directory for each run of the bundle. After restart a grant can still be visible without a proposal.

The example enables `readSchedulerRoster` in `deployment.json`. It defaults to false and requires a bundled scheduler when enabled. The launcher supplies `remote.namedQueue.schedulerRoster` from the scheduler configuration at startup and rejects this field in `gateway.json`. Use identical resolved registry and ledger paths in both configurations. Restart the bundle to pick up route changes.

The example enables `remote.namedQueue.readRouteHolds` in `gateway.json`. It defaults to false and requires the disclosed roster. *Machine status* shows {bpref "scheduled-evaluator-selection"}[held grants] per claimant, including completed assignments awaiting release. Zero means the ledger reported none for that claimant. An absent column means no reading is available. Enable this only for viewers authorized to see counts across all jobsets sharing the queue.

The example sets `remote.namedQueue.readRouteChecks` in `gateway.json` and `enableRouteCheck` in `worker.json`. Both switches default to false. The gateway requires a disclosed scheduler roster for these checks. Each operations read, including *Queue Runner Status*, can spend up to one second on worker calls. *Machine status* reports the results. A worker can confirm its route even when the pool is full.

For a previously activated named SQLite queue, *Machine status* can also show {bpref "scheduled-evaluator-selection"}[measured populations]. This option is absent from the example. Enable the roster and supply a protected `remote.namedQueue.routeLoads` object in `gateway.json` only when viewers may see these readings.

* Pin `history` and `scope` to the lowercase hex identities in `hydra_resource_reserved_lineage` and `hydra_resource_worker_scope` from the original ledger. Supply one entry in `sources` per `realizationWorkers` route in order. Copy the route into `route`, give the measured population a public `population` label and configure its independent `meter`.
* In `meter`, set an absolute `sample` path, positive `maxAgeUsec` for the first reading and positive `persistUsec` for the final reading. Set `expected` independently to the worker, scope, incarnation and clock of the meter. For a Linux service use the {bpref "warm-pool-pressure-evidence"}[pinned collector] with the boot, invocation and cgroup epoch. Renew the mapping when that population changes.
* Publish complete pair files by atomic replacement in a protected local directory. Use `hydra-phase-collect --baseline` or a trusted relay. Each operations request reads up to 64 KiB plus an overflow check per file. Keep these regular files promptly readable. An unavailable file leaves its row without quantities. CPU is the rounded-up interval average in milli-threads. Memory, when present, is a final gauge in the stated basis. A Nix daemon can serve unrelated clients. Never add readings across routes that share a population.

Wait for work to settle before Ctrl+C. Interruption can leave a slot charged. Keep inputs and profiles stable and preserve the three databases in `_out/local-scheduled` together. After restart, reopen a successful build. The gateway can recover the {bpref "scheduled-evaluator-selection"}[recorded path and steps] for its winning dispatch without a live worker reply.

The example enables two independent options, both off by default. The direct worker’s `retainObservations` requests best-effort recording in the named SQLite ledger. The gateway’s `remote.namedQueue.readRetainedObservations` allows history reads for claimants in `resultWorkers`. Protect the ledger and restrict access to callers authorized to see past results. Records take space and have no automatic expiry.

Only a successful lookup with no record permits a live probe when history reads are enabled. If mandatory reads succeed, a missing observation table, a lock blocking the optional read or a conflicting record hides worker details while preserving the verdict. Neither the path nor the claimant establishes current availability.

## Showing a received named publication

After {ref "named-delivery-deployment"}[issuing and confirming a named delivery], add `namedPublication` inside the scheduled gateway's `remote` object. Bind it to the provisioned gRPC receiver on the same trusted route used for delivery. For each selected output, map its project, jobset, invocation and segmented job name to the protected sender acknowledgement file.

```
{
  "namedPublication": {
    "receiver": "archive",
    "host": "receiver.internal",
    "port": 50075,
    "deadlineMs": 1500,
    "maxBytes": 1048576,
    "acknowledgements": [
      {
        "project": "demo",
        "jobset": "main",
        "invocation": "23",
        "job": ["packages", "x86_64-linux", "hello"],
        "output": "out",
        "path": "/var/lib/hydra/delivery/23-hello-out.ack.json"
      }
    ]
  }
}
```

Give the gateway read access to the acknowledgement and its protected companions. Keep their paths distinct on the filesystem. The gateway checks the original registration, selected grant and first receiver reference before asking for a fresh observation. It reads ordinary worker results first and uses the remaining observation budget for each receiver call. Missing or inconclusive delivery evidence preserves the {bpref "scheduled-evaluator-selection"}[worker result]. Separate observations certify individual outputs.

## Comparing two evaluators locally
%%%
tag := "local-evaluator-comparison"
%%%

Linux, flakes and a running Nix daemon are required. Run from the checkout root. Keep the output link to pin both configuration and alternate evaluator.

```
mkdir -p .lake/tmp _out
export TMPDIR="$PWD/.lake/tmp"
nix build .#hydra-evaluator-comparison --out-link _out/comparison-config
nix run .#hydra -- ./examples/evaluator-comparison/deployment.json
```

Trigger [Iets](http://127.0.0.1:3001/jobset/compare/iets) and [nix-eval-jobs](http://127.0.0.1:3001/jobset/compare/nix-eval-jobs) once each. Both `greeting` paths should contain `greeting.txt` with `Hello from Hydra!`. Ctrl+C stops the bundle.

* Gateway and evaluator listen on loopback ports 8090 and 50061. Keep `examples/local/jobs.nix` stable. Retain `gateway.sqlite` and `evaluator.sqlite` in `_out/evaluator-comparison`. Restart preserves bindings but can lose the observed output path. Retrigger to compare again.
* Both use the same options and daemon, so reuse is possible. Moving databases leaves source and store dependencies behind. Check {ref "evaluator-comparison-check"}[timings] and {ref "scheduled-cross-host-checks"}[independent stores] separately. Agreement on one output leaves coverage open.

## Comparing both evaluators through the queue
%%%
tag := "local-scheduled-comparison"
%%%

Keep the {ref "local-evaluator-comparison"}[configuration link]. From the checkout root run as a regular Linux user with daemon access.

```
nix run .#hydra -- ./examples/evaluator-comparison/scheduled.json
```

Trigger [Iets](http://127.0.0.1:3002/jobset/compare/iets) and [nix-eval-jobs](http://127.0.0.1:3002/jobset/compare/nix-eval-jobs) on unchanged inputs. After both builds succeed, compare the latest run IDs and *Evaluator-reported path* against the daemon. Run from the checkout root with `curl`, `jq` and `cmp`.

```
(
  set -eu
  for job in iets nix-eval-jobs; do
    url="http://127.0.0.1:3002/jobset/compare/$job"
    run=$(curl -fsS -H 'Accept: application/json' "$url" |
      jq -ec '.latest | select(.status == "succeeded")')
    drv=$(printf '%s' "$run" | jq -er '.builds[0].derivationPath')
    out=$(nix-store --store daemon --query --outputs "$drv")
    test "$out" = "$(printf '%s' "$run" | jq -er '.builds[0].reportedPath')"
    printf '%s run %s\n%s\n%s\n' "$job" "$(printf '%s' "$run" | jq .id)" "$drv" "$out"
    cmp examples/local/files/greeting.txt "$out/greeting.txt"
    cat "$out/greeting.txt"
  done
)
```

Expect distinct run IDs, identical derivations, one declared output and `Hello from Hydra!` twice. The daemon may reuse the result. The byte check establishes current readability. Garbage collection can remove the output.

* Keep `registry.sqlite`, `evaluator.sqlite` and `ledger.sqlite` together in `_out/scheduled-comparison`. Gateway, evaluator and worker use loopback ports 8091, 50062 and 50072.
* One evaluation slot and one build slot. Trust direct success only with trusted clients and daemon, a synchronous built-in builder and no work outliving either return. Resolve charges left by interruption before changing configuration.

## Trying two evaluator services

Stop the scheduled bundle. Keep the configuration link. Initialize once from the checkout root. Restart with the second command.

```
nix run .#hydra-init-evaluator-comparison -- _out/dual-comparison
nix run .#hydra -- _out/dual-comparison/deployment.json
```

Trigger both jobsets on port 3002. Either evaluator can serve either jobset. Each has a protected journal and one slot. The gateway, shared build slot and trust assumptions stay unchanged. Keep checkout and state paths fixed. Initialization refuses even partially created directories.

Inspect grants with SQLite.

```
sqlite3 -readonly -header -column _out/dual-comparison/state/ledger.sqlite '
  SELECT request_id, operation, claimant, CAST(resource AS TEXT) AS resource, slot_held
  FROM hydra_resource_reserved_grants JOIN hydra_resource_reserved_charges
  USING (request_id, generation, operation)
  WHERE assignment IS NOT NULL
  ORDER BY length(request_id), request_id;'
```

Evaluation `request_id` equals run ID. Claimants 7 and 8 use ports 50062 and 50063. The planner can choose 8 while 7 is charged or reuse 7 after release. Builds have separate IDs and claimant 19. `slot_held = 0` records release only.

## Running the named queue under the supervisor

Place `deployment.json` beside the {ref "named-queue-deployment"}[scheduled jobset files]. Assign distinct `127.0.0.1` ports.

```
{
  "stateDirectory": "./scheduled-state",
  "gateway": "./gateway.json",
  "evaluator": "./evaluator.json",
  "worker": "./worker.json",
  "scheduler": "./queue.json"
}
```

:::table +header
* * Role
  * Required agreement
* * Gateway
  * Set `remote.namedQueue`. Omit `remote.realizationWorker` and `remote.reservations`. Match `remote.registry.database` to queue `registrations`.
* * Queue
  * Match `ledger` to `remote.namedQueue.ledger`. Match pool and limits. Keep registry and ledger separate.
* * Evaluator
  * Match authority, host, port and claimant in `evaluators`. Set `enablePrelaunch` for a {ref "journal-provisioning"}[protected journal].
* * Worker
  * Set `ledger.backend` to `named-sqlite`, `ledger.durableLaunches` to `true` and `ledger.database` to the queue ledger. Match pool and limits. `ledger.claimant` selects the `realizationWorkers` port. Without `managedNix` set `allowUnsettledWorker` and account for held charges.
:::

* *Alternatives.* Replace `evaluator` with `"evaluators": ["./evaluator-1.json", "./evaluator-2.json"]`. Give each {ref "evaluation-alternatives"}[offered authority] one file, matching `prelaunchAuthority` and separate absolute journal path. File order is immaterial. Omit both fields for external evaluators, keeping gateway and queue routes.
* *Paths.* Resolve both registry paths and all three ledger paths against `deployment.json`, including for symlinked role files. The launcher checks agreement and writes private temporary configurations under the locked state directory. External roles need absolute database paths.
* *Start.* Run `nix run .#hydra -- ./deployment.json`. Once the site responds, `reconcile`, `execute-evaluations` and `execute-realizations` loop on one queue file.
* *Separate scheduler.* Omit `scheduler`, `planner` and `worker` and start the named worker separately. A bundled worker without `scheduler` uses gateway dispatch.
* *Migration.* Preserve registry, ledger, journal and execution boundary when moving named jobs. For gateway dispatch to named queue, resolve outstanding work before retiring the old deployment. Use a fresh registry and ledger.

## Supervising the planner
%%%
tag := "local-planner-deployment"
%%%

The scheduled comparison defaults to inline planning. Stop it with Ctrl+C. Replace the following top-level fields in `examples/evaluator-comparison/scheduled.json`. Choose `reference` or `highs`, restart and submit fresh triggers.

```
{
  "scheduler": "../../_out/comparison-config/scheduled-queue-grpc.json",
  "planner": {"backend": "reference", "host": "127.0.0.1", "port": 50080}
}
```

Match the listener to queue `remotePlanner` or, without a scheduler, to gateway `realizationPlanner` with nonempty `workers`. Both ends must use `127.0.0.1` and the same unused port. The launcher forwards optional `requestBytes` and `replyBytes` (1 to 4,194,304 each). Omitting `planner` preserves the client endpoint. Remove both for inline planning.

The supervisor sends an empty service name to `grpc.health.v1.Health/Check`. Both planners ignore the name. A serving listener can reject a snapshot or lack HiGHS. Test an {ref "check-planner"}[actual plan]. See {ref "placement-inputs-deployment"}[standalone configuration].

# Running on two machines
%%%
tag := "two-host-deployment"
%%%

The walk-through in `examples/two-hosts/README.md` uses two Linux hosts on a trusted private network. On each machine, run `nix build .#hydra-init-two-hosts --out-link _out/two-host-tools`. The initializer writes each role’s configuration once. Keep both state directories for restart.

Use `examples/nixos-fleet/README.md` to manage these roles with NixOS and systemd. The `nixos-fleet` check provisions two VMs, submits remote work, restarts the services with the original identities, then replays the first trigger and submits fresh work. One controller hosts the scheduling ledger. The worker keeps its evaluation journal and outputs locally. Garbage collection can remove the outputs.

:::table +header
* * Order
  * Machine and service
  * What crosses the boundary
* * 1
  * Worker, evaluator on port 18060
  * Give the workstation the journal identity.
* * 2
  * Workstation, web UI on loopback port 3003
  * The scheduler records the evaluator identity and initializes its ledger.
* * 3
  * Workstation, launch authority on port 18075
  * Give the worker the ledger history and scope.
* * 4
  * Worker, builder on port 18070
  * The builder checks launch permission with the workstation.
:::

Submit `demo/hello` after all four services are ready. The UI displays a path in the worker’s store. Evaluation and realization share that store. The workstation needs neither a derivation copy nor an output copy. The {ref "two-host-system-map"}[call directions] determine which service must listen on each host.

The identities prevent accidental reuse of a different history. Restrict the cleartext connections to trusted peers. This deployment has a single control host. Losing contact can leave a grant charged.

# Host capabilities
%%%
tag := "host-capability-deployment"
%%%

:::table +header
* * Host
  * Available routes
* * Linux
  * Direct Nix or systemd with cgroup v2 for managed evaluation and builds. The optional {bpref "iets-evaluation-backend"}[meter] observes one identified execution.
* * Apple Silicon Darwin (`aarch64-darwin`)
  * App and package attributes evaluate for `hydra`, `hydra-web`, `hydra-evaluator-worker` and `hydra-realization-worker`. For managed evaluation and realization, use remote Linux providers with systemd and cgroup v2.
:::

The {ref "check-launcher-profiles"}[launcher checks] cover eight x86-64 Linux VM cases and native Arm Linux runs with direct, separately supervised and bundled services. Darwin coverage is limited to package evaluation. Check all three host package sets from a checkout with cached flake inputs.

```
nix eval --offline --impure --json --file scripts/check-platforms.nix
```

This evaluates the {ref "check-launcher-profiles"}[three launcher profiles] and production derivations for both Linux targets and Apple Silicon Darwin. It checks role order, worker and evaluator tool paths and the dependencies of six shared libraries. Only Linux supplies `systemd-run` through those wrappers and includes `hydra-managed-build` and `hydra-phase-collect` in production. Note that the Darwin evaluator still imports the Linux telemetry adapter. The evaluator and worker accept explicit `systemdRun` paths. Supplying a path cannot establish Linux supervision or cgroup semantics on Darwin. Selecting the meter at executable assembly remains open. That change must handle configured telemetry explicitly.

Cross-compilation on Linux produced arm64 Mach-O binaries for the two {bpref "queue-recording-forecast"}[process meter] helpers. Checking the meter on a live process requires an Apple silicon host.

The direct store command is `nix run .#hydra-web -- ./gateway.json`. Omit `managedIets` for a direct evaluator. A `grpc://` store requires a Nix plugin independently of Hydra gRPC.

For reusable capacity on Darwin use a direct store or a remote worker with {bpref "worker-settlement-quiescence"}[settlement evidence]. Every execution boundary must identify the occurrence, prevent duplicate launches and account for delegated work before release. Process exit alone is insufficient. Unsupported measurements remain unavailable.

# Scheduling and service boundaries

:::table +header
* * Route
  * Decision
* * Process-local store
  * Optional external advice precedes charging a worker call slot.
* * Native durable dispatch
  * The retained assignment fixes the worker and profile across policy changes.
* * Headless queue
  * One slot pool or {bpref "durable-queue-admission"}[overlapping named limits] for evaluations and builds. SQLite checks and charges atomically.
* * {bpref "placement-snapshot-interface"}[Placement]
  * Plan against machine and shared limits. For {ref "worker-locality-deployment"}[locality], eligible workers query their stores. The planner receives costs.
:::

The queue recovers receipts and submits grants against current authority. Execution, settlement and {ref "warm-worker-deployment"}[replica control] run separately. Preserve journal identities and assignments across endpoint changes.

# Lean gRPC endpoints
%%%
tag := "lean-grpc-endpoints"
%%%

The {ref "lean-web-deployment"}[web gateway] accepts HTTP jobset commands. `hydra-scheduler reconcile` admits enrolled work to the {ref "headless-admission-deployment"}[queue]. No listed RPC submits an arbitrary flake.

Use the {bpref "grpc-method-lookup"}[full method path], for example `/hydra.worker.v1.RealizationWorker/Control`.

:::table +header
* * Protobuf service
  * Client and calls
* * `hydra.scheduler.v1.Scheduler`
  * `remotePlanner` targets `hydra-scheduler` or `hydra-scheduler-highs`. Reconciliation uses {bpref "grpc-snapshot-planner"}[`Plan`] on bounded windows. Advice reserves nothing.
* * `hydra.scheduler.v1.SnapshotUpload`
  * Enable `--upload-bytes` on `hydra-scheduler` for the {bpref "grpc-snapshot-planner"}[paged client] `Hydra.Scheduler.Grpc.Upload.planBefore`. `Begin`, `Append`, `Finish`, `Read`, then best-effort `Release`.
* * `hydra.registry.v1.JobsetRunRegistry`
  * `remote.triggerRegistry.listeners` connects to colocated `hydra-trigger-registry` processes sharing SQLite. {bpref "native-trigger-registry"}[`Register`, `Lookup`, `Latest`, `Page` and `Inventory`]. Admission reads SQLite directly. Standalone listeners can also serve a PostgreSQL registry.
* * `hydra.adhoc.v1.BuildIngress`
  * {ref "local-build-ingress-deployment"}[`hydra-build-ingress`] accepts approved builds and observes their retained registration, decision, and grant from a named queue.
* * `hydra.evaluator.v1.JobsetEvaluation`
  * Queue `evaluators` target `hydra-evaluator-worker`. `execute-evaluations` calls {bpref "managed-start-recovery"}[`Start`] or, for protected journals, `StartAtAuthority` and {bpref "headless-named-evaluation-consumer"}[`Prelaunch`].
* * `hydra.evaluator.v1.ReportPages`
  * Same evaluator. {bpref "grpc-evaluation-journal-page"}[`ReadPage` or `ReadPageAtAuthority`]. Large reports and oversized metadata can use {bpref "grpc-evaluation-journal-page"}[`ReadBlobChunk` or `ReadBlobChunkAtAuthority`] across report, {bpref "grpc-evaluation-journal-page"}[record component], {bpref "grpc-evaluation-journal-page"}[terminal], and {bpref "grpc-evaluation-journal-page"}[open-source] kinds.
* * `hydra.worker.v1.RealizationWorker`
  * Queue `realizationWorkers` target `hydra-realization-worker`. `execute-realizations` calls {bpref "grpc-worker-control"}[`Control`] on an assigned dispatch. Actions are `BIND`, `START`, `OBSERVE`, `REVOKE`, `CONFIRM_QUIESCENCE`, `COMPLETE` and `SETTLE`.
* * `hydra.activities.v1.WorkerActivities`
  * Enable `recordActivities` on a direct named worker. With `remote.namedQueue.resultWorkers` and `remote.namedQueue.readActivities`, the gateway can call {bpref "headless-named-realization-consumer"}[`Read`] after a live result. {bpref "worker-cache-start"}[Attributing the list to the worker] requires faithful decoding and pairing the same request and reply bytes with its successful handler.
* * `hydra.authority.v1.WorkerRoute`
  * Set `enableRouteCheck` to `true` on the named worker’s control listener. `hydra-realization-worker --check-route FILE` calls {bpref "grpc-worker-control"}[`Check`]. Each retry needs a fresh challenge. A {bpref "worker-scoped-trace"}[paired success] checks history, claimant and active scope at that read. It grants no launch permission.
* * `hydra.authority.v1.NamedAuthority`
  * Direct worker `namedAuthority` targets `hydra-realization-worker --serve-named-authority` beside the ledger. {bpref "registered-worker-start"}[`Invoke`] supports `VERIFY`, `PERMISSION`, `CURRENT`, {bpref "named-authority-exchange"}[`CLAIM`], `RETIRE`, `RESOLVE` and `RELEASE`. Warm pools use `CLAIM_AT` to identify the worker instance.
* * `hydra.authority.v1.ManagedAuthority`
  * The {ref "remote-managed-headless"}[managed worker and detached executor] use {bpref "registered-worker-start"}[`Invoke`] for managed claims, inventory, retirement evidence and publication checks. The same authority serves common `NamedAuthority` operations with direct claims disabled.
* * `hydra.footprint.v1.WorkerFootprint`
  * Configure a named claimant and dynamic launch scopes for one target. Match `footprintScope` pins for {bpref "worker-locality-roster-execution"}[`Observe`]. `perStore` also supports {bpref "worker-locality-roster-execution"}[`ObserveGroup`].
* * `hydra.delivery.v1.Receiver`
  * `hydra-realization-worker --serve-named-receiver` handles {bpref "named-sender-delivery"}[`Reconcile`] for one {ref "named-delivery-deployment"}[delivery]. `PROBE` checks retention, `INSTALL` can fetch from the cache and `OBSERVE` checks a specific reference.
* * `hydra.baseline.v1.Baseline`
  * `hydra-phase-collect --relay-baseline` calls {bpref "warm-pool-pressure-evidence"}[`Latest`] on `--serve-baseline` and publishes accepted pairs to a file.
:::

The {bpref "worker-control-exchange"}[worker model] fixes dispatch and lineage. The native reply omits internal lineage and the phase pair. A {bpref "worker-advance-projection"}[lost reply] can leave launch uncertain.

`/grpc.health.v1.Health/Check` probes planner, evaluator, trigger registry, build ingress and realization worker listeners. The named authority, receiver and baseline listeners have their own endpoints. `Completion` and `DurableCompletion` are test services. The {ref "nix-grpc-store-deployment"}[Nix store transport] has separate endpoints.

# Build notice inboxes

Ordinary unscheduled jobsets on SQLite or a fixed PostgreSQL registry can opt in to {bpref "build-decision-notification-projection"}[historical build decisions]. Provision one sender journal and a different inbox per subscriber.

For SQLite use absolute paths.

```
nix run .#hydra-web -- --provision-notifications /var/lib/hydra/notification-sender.sqlite
nix run .#hydra-web -- --provision-notifications /var/lib/hydra/team-inbox.sqlite
```

For a {bpref "build-decision-notification-projection"}[PostgreSQL journal], point a libpq service at one fresh database. Use an absolute path to the service file.

```
nix run .#hydra-web -- --provision-postgres-notifications /etc/hydra/notifications.conf team-inbox
```

Save the printed identities. In `remote.notifications`, set `sender` and each subscriber's `inbox` to their journal configurations. SQLite uses `database` and `identity`. PostgreSQL uses `backend: "postgres"`, `serviceFile`, `service` and `identity`. Each entry in `subscribers` also has `name` and `generation`.

Choose the provider for each journal before binding the roster and preserve the order, providers and identities through restart. SQLite binds on first startup. Omit `remote.notifications.sourceIdentity` for SQLite.

For a {bpref "build-decision-notification-projection"}[fixed PostgreSQL source], set `remote.registry.backend` to `postgres`. Supply `remote.registry.postgres.service` and an absolute `remote.registry.postgres.serviceFile`. Use ordinary realization without a named queue, realization reservation pool (`remote.reservations`), native worker or gateway publication. Omit `sourceIdentity` for this one provisioning command.

```
nix run .#hydra-web -- --provision-postgres-notification-source ./jobsets.json
```

Save the printed identity outside the database. Set `remote.notifications.sourceIdentity` to that value before starting any gateway. If the reply is lost, verify the database and roster independently before reading `encode(identity, 'hex')` from `hydra_notification_source.publisher`.

Use durable storage and restrict writes to configured peers. Older gateways and gateways with notifications disabled do not enforce this publisher check. Protect the registry and journals against stale writers, rollback and copies carrying the same identities.

Set `remote.notifications.wakeOnChange` to `true` to let a file change during a pass skip one two-second wait. SQLite projection watches the registry file. PostgreSQL projection polls periodically. A subscriber with a SQLite sender watches that file independently, so even its own acknowledgement may trigger another pass. Subscribers with a PostgreSQL sender poll periodically. The default is `false`. Changing the setting preserves the journal binding.

Modification times can miss changes. A change during sleep does not interrupt that sleep. The {bpref "sqlite-held-service"}[wake policy] always waits after an immediate repeat. Every pass still reads the authoritative inventory.

An inbox acknowledgement records admission. Sending an email, calling a webhook, or publishing an output requires an independent recipient or delivery adapter.
