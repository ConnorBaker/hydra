import Hydra.Completion.Promotion
import Hydra.Completion.Postgres
import Hydra.Completion.Postgres.Promotion
import Hydra.Completion.Promotion.PartitionFence
import Hydra.Completion.Promotion.SharedWriter
import Hydra.Completion.PromotionRefinement
import Hydra.Completion.PromotionRoute.Postgres
import Hydra.Denotation.AuthorityHandoff
import Hydra.Denotation.AuthorityPromotion
import Hydra.Denotation.Fencing
import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"
set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Deployment and failover" =>
%%%
tag := "deployment"
%%%

Start with the smallest setup that exercises the work you need. For a local jobset, run the {ref "lean-web-deployment"}[web app]. To submit work from CI, try the {ref "headless-admission-deployment"}[headless example].

:::table +header
* * Task
  * Configuration
  * Check
* * Share a queue between jobsets
  * {ref "named-queue-deployment"}[Register a browser trigger] and {ref "queue-loops-deployment"}[run the scheduler loops].
  * {ref "local-scheduled-checks"}[Queued evaluator comparison]
* * Run services on separate hosts
  * Connect {ref "remote-evaluator-deployment"}[evaluators] and {ref "named-authority-deployment"}[direct workers].
  * {ref "scheduled-cross-host-checks"}[Cross-host builds]
* * Choose where a job runs
  * Configure {ref "placement-inputs-deployment"}[placement and scheduling inputs].
  * {ref "worker-locality-checks"}[Input locality]
* * Deploy with Helm
  * Choose {ref "kubernetes-helm-deployment"}[web gateways or reusable workers].
  * {ref "kubernetes-failure-checks"}[Gateway failover] and {ref "warm-worker-checks"}[worker scaling]
* * Recover from an interruption
  * Check {ref "queue-recovery-deployment"}[evaluation attempts], {ref "warm-worker-inspection"}[worker gates] or {ref "promotion-deployment"}[writer handoff].
  * {ref "prelaunch-checks"}[Lost starts] and {ref "partition-fence-fixture"}[writer isolation]
:::

For an existing deployment, identify {ref "shared-authority-deployment"}[which decisions need shared authority] before adding {ref "replicated-controllers-deployment"}[controller replicas]. The {ref "service-lifecycle"}[Rust and Perl services] have their own restart behavior.

# Web UI and Lean control plane
%%%
tag := "lean-web-deployment"
%%%

The deployment goal is a configurable `nix run` app that starts the site and Lean control plane together. Operators configure jobsets, evaluators, workers, artifact destinations, and persistence. Evaluation and realization can run on separate hosts. A scheduler uses current worker capability and accepted discovery evidence, so eligible builds can start while evaluation continues. See {bpref "report-materialization-contract"}[report registration], {bpref "scoped-grant-admission-loop"}[grant admission], and {ref "candidate-nix-backends"}[store and evaluator deployment].

The web layer submits jobset commands and reads evaluation, queue, and result observations through a service interface. A user can follow an attributed job report through admission to its outcome. Successful evaluation, successful realization, and availability at a destination are distinct observations. See {bpref "job-membership"}[membership], {bpref "recover-committed-completion"}[completion], and {bpref "resolved-store-observation"}[store observation].

For a bundled deployment use the {ref "local-hydra-deployment"}[supervisor]. Check {ref "host-capability-deployment"}[host requirements] before choosing a managed execution mode. For a standalone gateway, start with the jobset file below.

## Running the web app

Use the following example with a locked local flake exporting `hydraJobs.ci.job`. Save it as `jobsets.json` and set `source` to the actual flake path.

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

Open `http://127.0.0.1:3000/`, select the jobset, and choose *Evaluate jobset*. Refresh its page to see evaluation status, each admitted output's realization status, and the successful output's store path. The optional arguments after the configuration file override the web and gateway ports, which default to 3000 and 8089. Both listeners bind to IPv4 loopback. The launcher supplies the pinned `iets` and Nix tools. Set `HYDRA_WEB_STATE_DIR` to choose where the web process keeps its local files. The first implementation reads and realizes derivations through one shared store. Set `tools.store` to select an alternate shared store while keeping the launcher's pinned executable paths. The default is `daemon`.

The Perl app uses the `hydra-web-gateway` service to list jobsets, read their current observations, and submit triggers. With the local configuration above, the gateway keeps the latest run for each jobset in memory. A trigger during an active run returns the identity of the work already in progress. The {bpref "jobset-trigger-coalescing"}[coalescing law] states when evidence for that work can discharge another evaluation request under a stated policy.

On TERM or INT, the gateway stops serving requests, closes admission to its local evaluator scope, and waits for the evaluator processes it terminates. A remote gateway closes its recovery scope and requests cancellation of its local reconciliation tasks. Shutdown can finish while a remote call is still outstanding. A remote producer keeps its own lifecycle, and a Nix daemon or external worker needs its own whole-attempt quiescence evidence.

Selected outputs can start when their accepted reports arrive. The run succeeds when evaluation succeeds and all configured selections are realized. A missing selected output fails this run, while proving absence in the evaluator's report still requires coverage. Recovering an accepted command after restart requires its durable association with the attributed evaluation and work.

The packaged `jobset-gateway` VM test passed. It submits triggers through the Perl site for two configured jobsets, checks a run identity from evaluation through completion, and checks both rendered results and artifact bytes. The separate {ref "verification"}[early dispatch fixtures] exercise realization while discovery continues.

The launcher shutdown case starts the packaged app directly, sends TERM during gated local evaluation, and checks that the app reaps its evaluator and stops the evaluator's process group. An evaluator started outside the app remains live.

## Running separate services locally
%%%
tag := "local-hydra-deployment"
%%%

Run `nix run .#hydra -- ./deployment.json` to start the Perl site and Lean gateway. The supervisor can also run local evaluators, a realization worker, the scheduler and a gRPC planner. It waits for the standard gRPC health checks of bundled workers and the planner before starting the web processes. The following example uses the gateway's own dispatch path.

```
{
  "stateDirectory": "./hydra-state",
  "gateway": "./gateway.json",
  "evaluator": "./evaluator.json",
  "worker": "./worker.json"
}
```

Use the standalone role configurations for {ref "remote-evaluator-deployment"}[remote evaluation] and {bpref "web-native-worker-realization"}[native realization]. The config files are resolved relative to `deployment.json`. The gateway's `remote.evaluator` and `remote.realizationWorker` supply the ports for their bundled roles. Each bundled role uses `127.0.0.1`. Optional `webPort` and `gatewayPort` select distinct ports and default to 3000 and 8089. Omit either role file to use the gateway's deployment configuration for that role.

The supervisor keeps a private, durable state directory and takes an exclusive lock there for the lifetime of the deployment. Keep the journal and registry paths stable across restarts. On the gateway dispatch path, a bundled native realization worker enables durable launches and uses the gateway's SQLite database, pool and slot limit. Its derivation and output profiles follow the standalone worker configuration. When you configure `managedNix` on Linux, the supervisor provisions its boundary directory and the launcher account needs permission to start systemd services.

For a bundled worker with the ordinary Nix execution adapter, omit `managedNix` from the worker config and set `"allowUnsettledWorker": true` in `deployment.json`. The gateway can present a terminal build result while a consumed hold stays charged. Reusable capacity requires positive evidence that the execution boundary has settled the whole attempt.

An unexpected child exit stops the deployment. The supervisor requests shutdown and keeps each process group's identity until its last signal. The configured execution boundary owns managed build units.

### Comparing two evaluators locally
%%%
tag := "local-evaluator-comparison"
%%%

On Linux with flakes and a running Nix daemon, run these commands from the checkout root. The first Nix command pins the example configurations and the alternate evaluator through the output link. Keep the link while using this deployment.

```
mkdir -p .lake/tmp _out
export TMPDIR="$PWD/.lake/tmp"
nix build .#hydra-evaluator-comparison --out-link _out/comparison-config
nix run .#hydra -- ./examples/evaluator-comparison/deployment.json
```

Open [Iets](http://127.0.0.1:3001/jobset/compare/iets) and [nix-eval-jobs](http://127.0.0.1:3001/jobset/compare/nix-eval-jobs). Choose *Evaluate jobset* once on each page and refresh until both builds succeed. Compare the output paths for `greeting`. Each should point to a directory containing `greeting.txt` with the text `Hello from Hydra!`. The gateway and evaluator use loopback ports 8090 and 50061. Press Ctrl+C to stop the bundle.

These jobsets use the same relative source, options, selected output and Nix daemon. The second build can reuse the first result. Agreement on this selection leaves coverage and performance open. Use the {ref "evaluator-comparison-check"}[timed report check] for evaluator samples and the {ref "scheduled-cross-host-checks"}[scheduled comparison] for independent build stores.

Keep the checkout and source files stable. The supervisor starts both services in `examples/evaluator-comparison`, where `../local/jobs.nix` names the input. The SQLite files are `_out/evaluator-comparison/gateway.sqlite` for the registry and `_out/evaluator-comparison/evaluator.sqlite` for the journal. They preserve bindings across restarts, but the gateway can lose its observation of the output path. Trigger fresh runs to compare again. Moving the databases alone supplies neither the source nor its store dependencies to another host.

### Comparing both evaluators through the queue
%%%
tag := "local-scheduled-comparison"
%%%

On Linux, keep the {ref "local-evaluator-comparison"}[configuration link] and run the following from the checkout root as a regular user with access to the local Nix daemon.

```
nix run .#hydra -- ./examples/evaluator-comparison/scheduled.json
```

Choose *Evaluate jobset* on [Iets](http://127.0.0.1:3002/jobset/compare/iets) and [nix-eval-jobs](http://127.0.0.1:3002/jobset/compare/nix-eval-jobs). Keep the same inputs until both runs and both `greeting` builds show success. Compare the *Evaluator-reported path* on each page. The page follows the latest invocation, so check the run IDs if another trigger arrives.

To check each reported path against the daemon and read the result, run this in another terminal at the checkout root with `curl`, `jq` and `cmp` available.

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

Expect distinct run IDs, identical derivation paths, one common output and `Hello from Hydra!` twice. Here the derivation declares a single output. The query reads its declared address and `cmp` checks the greeting bytes currently readable there. The daemon can reuse the result. Keep `registry.sqlite`, `evaluator.sqlite` and `ledger.sqlite` together in `_out/scheduled-comparison`. The gateway, evaluator and worker use loopback ports 8091, 50062 and 50072 respectively.

The example has one evaluation slot and one build slot. It trusts successful direct returns for the evaluator and the synchronous built-in builder. Use only with trusted local clients and a trusted daemon when no delegated work can outlive either return. Interruption can leave a charge. Resolve outstanding work before changing the deployment. The example does not protect outputs from garbage collection.

### Trying two evaluator services

Stop the scheduled bundle and keep the configuration link above. From the checkout root, run the first command once to initialize a fresh private directory. Use only the second command for subsequent starts.

```
nix run .#hydra-init-evaluator-comparison -- _out/dual-comparison
nix run .#hydra -- _out/dual-comparison/deployment.json
```

Open the same two jobsets on port 3002 and trigger each. Both services can run either jobset. The initializer provisions separate protected journals and gives each its own evaluation slot. The gateway, builder, single build slot and direct completion assumptions remain as above. Keep the checkout and private directory at their original paths. Initialization refuses an existing directory, including one left by an interrupted setup.

To see the scheduler's decisions, run this read-only query from the checkout root with SQLite installed.

```
sqlite3 -readonly -header -column _out/dual-comparison/state/ledger.sqlite '
  SELECT request_id, operation, claimant, CAST(resource AS TEXT) AS resource, slot_held
  FROM hydra_resource_reserved_grants JOIN hydra_resource_reserved_charges
  USING (request_id, generation, operation)
  WHERE assignment IS NOT NULL
  ORDER BY length(request_id), request_id;'
```

For evaluation, match `request_id` to the run ID. Claimant 7 uses port 50062 and 8 uses 50063. The inline planner can choose 8 while 7 is charged. A short job can free its slot before the next submission, so both runs may use 7. Builds have separate request IDs and use claimant 19. A zero in `slot_held` means the charge has been released. It says nothing about output availability.

### Running the named queue under the supervisor

For shared admission of evaluation and realization, prepare the role files described in {ref "named-queue-deployment"}[Scheduling a browser trigger]. Save this as `deployment.json` alongside them. Both bundled worker routes must use `127.0.0.1` on distinct ports.

```
{
  "stateDirectory": "./scheduled-state",
  "gateway": "./gateway.json",
  "evaluator": "./evaluator.json",
  "worker": "./worker.json",
  "scheduler": "./queue.json"
}
```

* Set `remote.namedQueue` in the gateway. Point `remote.registry.database` and the queue’s `registrations` to the same SQLite file. Keep the ledger in a separate file. Match the queue’s `ledger`, pool and limits to `remote.namedQueue`.
* Match the gateway's evaluator authority, host and port and its evaluation claimant in `evaluators`. For a {ref "journal-provisioning"}[protected journal], set `enablePrelaunch` to `true` on that route.
* Configure the bundled worker with `ledger.backend` set to `named-sqlite`, the queue's ledger path in `ledger.database`, matching pool and limits, and `ledger.durableLaunches` set to `true`. Its `ledger.claimant` selects the loopback port in `realizationWorkers`. Without `managedNix`, set `allowUnsettledWorker` to `true` in `deployment.json` and account for holds that can remain charged. Omit the gateway's `remote.realizationWorker` and `remote.reservations`.

To bundle {ref "evaluation-alternatives"}[alternative journals] with the scheduler, replace the deployment's `evaluator` field with `"evaluators": ["./evaluator-1.json", "./evaluator-2.json"]`. Supply one file per offered authority. Give each a separate absolute journal path and the matching `prelaunchAuthority`. The supervisor matches services by authority regardless of file order. Use distinct loopback ports. To supervise the evaluators separately, omit both deployment fields and keep their routes in the gateway and queue.

For a bundled scheduler, relative paths in those two registry fields and the three ledger fields (`remote.namedQueue.ledger`, `ledger` and the worker’s `ledger.database`) resolve against the directory containing the deployment JSON, even when a role file links into the Nix store. The launcher checks agreement before starting the services and writes affected role configurations to private temporary files under the locked state directory. Use absolute database paths for separately launched roles.

Run `nix run .#hydra -- ./deployment.json`. Once the site responds, the supervisor runs `reconcile`, `execute-evaluations` and `execute-realizations` continuously against the same queue file. Open the site and choose *Evaluate jobset*. This route reports progress and decisions. A successful build alone gives no retention guarantee.

To supervise the three scheduler commands independently, omit `scheduler`, `planner` and `worker` from this bundle and start the named realization worker separately. Without `scheduler`, a bundled worker uses the gateway dispatch configuration above. When moving existing named jobs under supervision, preserve their registry, ledger, journal and execution boundary. Switching from gateway dispatch to the named queue requires a fresh registry and ledger. Resolve outstanding work under the original deployment before retiring it.

### Supervising the planner
%%%
tag := "local-planner-deployment"
%%%

The scheduled comparison plans inline by default. To try a separate gRPC planner, stop the bundle with Ctrl+C. Change the following top-level fields in `examples/evaluator-comparison/scheduled.json`, keeping the other fields. Choose `reference` or `highs`, restart the same deployment and submit fresh triggers.

```
{
  "scheduler": "../../_out/comparison-config/scheduled-queue-grpc.json",
  "planner": {"backend": "reference", "host": "127.0.0.1", "port": 50080}
}
```

For a named queue, match the planner to the queue’s `remotePlanner`. Without a scheduler, use a direct gateway with a nonempty `workers` list and match `realizationPlanner`. Both entries must specify `127.0.0.1` and the same port, distinct from all other listeners. The launcher passes the caller’s optional `requestBytes` and `replyBytes` to the listener. Each must be between 1 and 4,194,304 bytes. Omitting `planner` leaves any configured caller endpoint in effect. Remove the endpoint too to return to inline planning.

The supervisor sends `grpc.health.v1.Health/Check` with an empty service name. Both planners ignore the name. A serving reply shows that the listener answers the probe. Test an {ref "check-planner"}[actual plan] as well. A snapshot can fail validation and the HiGHS solver can be unavailable while the listener still answers. For a separate service, see {ref "placement-inputs-deployment"}[placement and scheduling inputs].

## Host capabilities
%%%
tag := "host-capability-deployment"
%%%

Scheduling, report delivery, and worker sessions use exact operations and evidence supplied by their interfaces. A deployment's execution boundary must establish which physical occurrence it controls, prevent another launch for that occurrence, and account for all its work before releasing a hold. The {bpref "worker-replacement-settlement"}[settlement law] states those requirements independently of the host and process manager.

On Linux and Apple Silicon Darwin, `nix run .#hydra-web -- ./gateway.json` can run the gateway and Perl site with a direct Nix store route. A bundle can also supervise a direct evaluator with `managedIets` omitted from its config. On Darwin, select a direct store route or a remote realization worker with settlement support when the deployment needs reusable worker capacity.

The Linux managed build and evaluation adapters use systemd and cgroup v2 to observe their configured process scopes. The optional {bpref "evaluator-cgroup-usage"}[cgroup meter] measures one identified execution. An alternative executor must supply the same retirement evidence at its own boundary, including for work delegated outside the first process. Service shutdown and a root process's exit each supply weaker observations. Measurements that the host cannot provide remain unavailable.

Native worker and evaluator gRPC carry Hydra's control and report messages. A `grpc://` Nix store additionally needs a compatible Nix store plugin at the points that use that store selector. The `hydra`, `hydra-web`, `hydra-evaluator-worker`, and `hydra-realization-worker` app and package attributes evaluate for `aarch64-darwin`. Runtime verification currently covers Linux.

## Scheduling and service boundaries

The web gateway accepts jobset commands and exposes evaluation and realization observations. The process-local store route can ask an external planner for advice before it charges an eligible worker's local call slot. Native durable dispatch binds work to its configured worker profile and uses the retained assignment. Updating a placement policy leaves an already granted dispatch bound to its original worker.

The {bpref "placement-snapshot-interface"}[placement interface] supports multiple resources, including machine-local and shared limits. The headless queue can share one unit-slot pool or check and charge {bpref "headless-named-capacity-admission"}[overlapping named limits] for its enrolled evaluations and realizations in one SQLite transaction. The standalone `Plan` RPC computes advice from a snapshot. The queue reads durable demand, recovers prior receipts, and submits grants against current authority. Worker execution and settlement consume those grants through separate interfaces. For {ref "worker-locality-deployment"}[worker locality], the queue asks each selected request’s eligible workers for missing input sizes. The inline or remote planner receives the costs. The worker queries its store. A {ref "warm-worker-deployment"}[warm pool] uses a separate process to control replicas.

A local deployment can put the browser frontend, gateway, evaluator, realization worker, and planner in separate processes. The native evaluator and worker endpoints already work over loopback. Preserve the journal identity and every outstanding assignment when changing a listener address. Only start a standalone planner for a controller configured to use it. The {ref "lean-web-deployment"}[current web app] starts the frontend and gateway, and the worker apps can be started independently.

## Lean gRPC endpoints
%%%
tag := "lean-grpc-endpoints"
%%%

For placement advice alone, call `Scheduler.Plan`. The {ref "headless-admission-deployment"}[headless queue] admits enrolled work through the `hydra-scheduler reconcile` command. Separate commands run the execution loops. The web gateway takes jobset commands over HTTP. None of these RPCs accepts an arbitrary flake for building.

* `Scheduler` — Point `remotePlanner` at `hydra-scheduler` or `hydra-scheduler-highs`. Reconciliation sends bounded windows to {bpref "snapshot-placement-service"}[`Plan`]. A proposal reserves no capacity.
* `SnapshotUpload` — Enable `--upload-bytes` on `hydra-scheduler` for the separate {bpref "native-placement-upload"}[paged client] `Hydra.Scheduler.Grpc.Upload.planBefore`. It uses `Begin`, `Append`, `Finish` and `Read`, then attempts `Release`. Reconciliation uses `Plan` directly.
* `JobsetRunRegistry` — The gateway can point `triggerRegistry.listeners` at colocated `hydra-trigger-registry` processes sharing its SQLite history for {bpref "jobset-registration-protected-replay"}[`Register`], `Lookup`, `Latest` and `Page`. The {bpref "jobset-registry-read-exchange"}[read API] also serves `Inventory`. Queue admission reads SQLite directly.
* `JobsetEvaluation` — Point the queue’s `evaluators` at `hydra-evaluator-worker`. `execute-evaluations` uses {bpref "evaluation-start-exchange"}[`Start`] for ordinary journals. A {ref "journal-provisioning"}[protected journal] replaces it with `StartAtAuthority` and {bpref "evaluation-prelaunch-race"}[`Prelaunch`].
* `ReportPages` — The same evaluator serves `ReadPage` and `ReadReportChunk`. Protected clients use {bpref "protected-journal-pull"}[`ReadPageAtAuthority` and `ReadReportChunkAtAuthority`] on that listener.
* `RealizationWorker` — Point the queue’s `realizationWorkers` at `hydra-realization-worker`. `execute-realizations` uses {bpref "grpc-worker-control"}[`Control`] for an assigned dispatch.
* `NamedAuthority` — A direct worker’s `namedAuthority` points back to `hydra-realization-worker --serve-named-authority` beside the ledger. `Invoke` carries {bpref "named-instance-claim"}[launch claims] and other authority operations.
* `WorkerFootprint` — With matching `footprintScope` pins, the queue asks the realization worker for {ref "worker-locality-deployment"}[missing input sizes] via `Observe`. The optional `perStore` policy can also call {bpref "worker-footprint-group"}[`ObserveGroup`].
* `hydra.delivery.v1.Receiver` — Run `hydra-realization-worker --serve-named-receiver` for one {ref "named-delivery-deployment"}[provisioned delivery]. `Reconcile` carries probes, installation requests and observations. The bytes travel through the binary cache.
* `Baseline` — Point `hydra-phase-collect --relay-baseline` at `--serve-baseline` on the measured host. The relay publishes an accepted {bpref "baseline-paired-poll"}[`Latest`] sample pair to a file.

The {ref "protocols"}[protocols and sessions] describe role behavior separately from encoding. For example, the {bpref "worker-control-exchange"}[worker exchange] fixes one dispatch and ledger lineage. A {bpref "worker-control-interruption"}[lost reply] can leave launch uncertain. `Health.Check` probes a listener. `Completion` and `DurableCompletion` are test services. The {ref "nix-grpc-store-deployment"}[Nix store transport] has its own endpoints.

# Running a headless admission queue
%%%
tag := "headless-admission-deployment"
%%%

If CI evaluates your flake, choose who owns the build. The Lean scheduler CLI has no general submission command.

Try the fixed greeting as a regular user on a trusted `x86_64-linux` or `aarch64-linux` host. The worker builds *without sandboxing* in a private Nix store. Run from the checkout root with flakes and IPv4 loopback available. Use a writable temporary directory that allows execution and has no `#` or `^` in its path.

```
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix run .#hydra-headless-example
```

In `examples/headless/`, the driver evaluates the derivation with Nix and `Register.lean` enrolls it. A separate planner, authority and worker communicate over loopback gRPC. The example trusts the foreground build to finish all charged work before returning. The driver verifies the output and checks that retrying the same request leaves the slot free. On normal exit it removes the store and SQLite files.

A worker on another host also needs access to the inputs and a way to deliver the output. Hydra does not serve the {ref "external-realization-ingress"}[proposed gRPC submission interface].

For an existing queue, go to {ref "reconciliation-deployment"}[reconciliation settings], {ref "named-queue-deployment"}[scheduled jobsets], {ref "scheduler-reports-deployment"}[planning and admission reports] or {ref "named-build-output"}[output delivery].

* *Keep your farm.* The {ref "nix-grpc-store-deployment"}[nix-grpc-store client] submits supported builds for scheduling independently of Hydra’s queue.
* *Request placement advice.* Send work, alternatives, capacity and current load to the {ref "lean-grpc-endpoints"}[`Plan` RPC]. Reserve capacity and dispatch work separately.
* *Run one output.* See `nix run .#hydra-run -- --help`. Give `hydra-run schedule` trusted Iets reports, source attribution and a selection. Pipe its JSON reply to `hydra-run agent NIX NIX-STORE STORE STORE-DIR` with the derivation available there. Require `work.realization.status` equal to `realized`. An unmatched selection can return null work with exit status zero.
* *Queue a realization.* A trusted Lean producer opens the {bpref "sql-realization-registry"}[registry] with `SQLiteRealizationRegistration.openRegistration` and calls `ensure` with a unique intent, placement descriptors and demands. Reuse the exact intent on retry. See `lean-tests/LaunchScope.lean`. Provision inputs and {ref "named-authority-deployment"}[direct workers]. Run `reconcile` and `execute-realizations` separately.
* *Trigger a configured jobset.* Restrict direct access to the {ref "local-scheduled-comparison"}[scheduled example]’s loopback gateway to authorized callers. HTTP 202 acknowledges registration. Reuse the token and body only for retries. Check the outcome separately.

```
curl -i --json '{"force":false,"triggerId":"ci-42"}' http://127.0.0.1:8091/api/v1/jobsets/compare/iets/trigger
```

The experimental Rust `hydra-ad-hoc` socket requires an initialized coordinator, queue runner and builder. Socket users have trusted upstream daemon access. For a derivation already in the coordinator’s store, run

```
nix-store --store unix:///run/hydra-ad-hoc/socket --realise "$drv"
```

## Configuring reconciliation
%%%
tag := "reconciliation-deployment"
%%%

Run `nix run .#hydra-scheduler -- reconcile ./queue.json` for one {bpref "durable-queue-admission"}[durable admission scope]. Add `--once` for a single reconciliation. Nix supplies SQLite.

For a continuous reconciler on a local filesystem with bounded metadata reads, set `"wakeOnRegistrationChange": true` in `queue.json` to let a change in the registration file’s modification time {bpref "registration-wake-bound"}[skip one wait]. The default is off. Single passes and equal registration and ledger path strings disable the check. The reconciler can miss or combine changes and never skips two consecutive waits in one run. Keep the regular polling interval and the separate worker loops.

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

### Register work and withdraw offers

The existing trigger and realization registration APIs supply the queue entries. Explicit run bindings and realization evidence carry a `placements` array. The scheduled gateway instead records either a single `evaluationPlacement` or an ordered `evaluationPlacements` array. The reader expands the registration using the invocation allocated by the registry. Each row carries `id`, `worker`, decimal string `operation` and `claimant`, and the worker's exact string `descriptor`. SQLite allocates evaluation invocations in its positive signed range. Open the realization registry using `DurableQueue.firstRealization` through `DurableQueue.lastRealization` so its allocations occupy the upper half of the unsigned range. For unit-slot dispatch, workers use the same logical grant ledger and interpret the retained descriptors. Enrollment expresses compatible work for that scope. Changing live eligibility or revoking an earlier placement requires a separate authority.

Set `"withdrawals": []` to enable or resume {bpref "retiring-live-admission"}[retirement-aware admission]. To authorize withdrawing an exact prepared first grant, supply a record such as `{"request":"17","generation":"0","operation":"41","claimant":"21","descriptor":"original"}` in this array. Use canonical decimal strings for the four identities and the original dispatch descriptor verbatim. The scheduler reads this trusted policy at startup. Deploy the same policy to the active schedulers for the ledger and keep the field present on every subsequent start. An empty array adds no withdrawals and preserves existing fences.

Omitting a scope can defer work until it becomes visible again. Permanent withdrawal requires an explicit record and a confirmed fence from the ledger. An exact policy record also vetoes a matching fresh offer before preparation. The fence preserves an original grant that already won, and running work follows its existing dispatch and settlement.

### Choose slots or named capacity

For named capacity, replace `slots` with a `resourceLimits` array such as `[{"name":"shared-io","maximum":2}]`. Each registered placement supplies an explicit `demand` array such as `[{"name":"shared-io","units":1}]` alongside its work descriptor. An omitted configured dimension has zero charge. Open a separate ledger for this mode and leave `withdrawals` absent.

The scheduled web evaluator requires at least one positive demand. The named queue can also admit a realization with an empty vector or all units set to zero. Such a grant can remain held while consuming zero configured units. To limit every concurrent build, assign a positive demand on the limiting resource to every eligible realization placement.

### Bound scans and preserve the registration history

Set `registrationPageSize` to a value from 1 to 256 for {bpref "bounded-registration-pages"}[bounded SQLite enrollment reads] with either local or remote placement. Each sweep visits one configured evaluation scope or the realization registry, using the turn and per-source keyset positions stored in the ledger. A round fixes each source's last key with an indexed lookup. Later appends wait for the next round, so they cannot keep an older deferred row from getting another turn while successful scans keep advancing. Wire limits can shorten the considered prefix without dropping its unsent tail.

Keep the same set of evaluation scopes and the same ledger across restarts. This controls how many registration rows the queue materializes for fresh work. Row byte sizes and recovery of the existing pending proposal journal have separate costs. Omitting the setting keeps the full mixed-registration observation. This scan guarantee assumes append-only enrollment and the same round protocol at every writer. A grant still requires eligibility, capacity and progress at the authority.

Keep one protected writable registration history for the ledger. On first use the scheduler records the registration database's two retained role identities in the ledger. Relocate the original history with its identities intact. Provision a new ledger for an independent history, and explicitly migrate any existing ledger whose requests or preparations predate the binding.

## Scheduling a browser trigger
%%%
tag := "named-queue-deployment"
%%%

Use a fresh SQLite registry for `remote.registry` and a separate SQLite ledger. The gateway and scheduler share both files. The realization worker can open the ledger locally or reach a {ref "named-authority-deployment"}[remote authority] for direct execution. The evaluator can run on another host with its own durable journal. Protect these histories and preserve them together across restarts. Drain prior untracked holds and fence their launchers before adopting an existing pool.

The scheduled `hydra-web-gateway` process needs SQLite access. It opens no local evaluation or realization runtime. Omit `tools` when each Iets route supplies `iets`, the absolute executable path on the producer host. Otherwise the route uses `tools.iets` or `HYDRA_WEB_IETS`. A profile with `nixEvalJobs` binds that executable instead. The bundled web launcher still supplies local tool defaults for direct execution.

Map the `example/main` jobset to evaluator profile `main` at ordinary evaluator authority `east`. For a protected journal, replace `east` in the gateway, scheduler route and selection rule with the provisioned identity and set `enablePrelaunch` on the scheduler route. The placement's `worker` is a planner label. Add this entry under `remote`. Omit `shards`, `evaluationAdmission`, `reservations`, `realizationWorker` and `publication` there, and omit top-level `workers` and `realizationPlanner`. The gateway registers triggers and displays evaluator progress, launch claims and decisions. A claim means execution may have started.

After success the {bpref "scheduled-report-path"}[scheduled observation] includes `reportedPath` only when exactly one entry matches the selected output name and supplies an absolute path. This is the evaluator's report. By default the gateway leaves `outputPath` and `publication` empty. For a floating output the page shows the derivation, even if a worker has since resolved and retained the result.

```
"namedQueue": {
  "ledger": "/var/lib/hydra-scheduler/ledger.sqlite",
  "pool": "ci",
  "resourceLimits": [{"name":"jobs","maximum":2}],
  "evaluationPlacement": {"worker":"east","operation":"17","claimant":"7",
                          "demand":[{"name":"jobs","units":1}]}
}
```

### Match the queue to the gateway

In a new `queue.json`, set `registrations` to the gateway's absolute registry path and copy `ledger`, `pool` and `resourceLimits` from `namedQueue`. Add the fields below. Each web scope is the compact JSON pair of project and jobset encoded as a string. For each authority and profile, match the complete set of retained jobset selections. Give each placement within a rule a distinct ID and operation. These examples assume the evaluator and worker see the same daemon store. Otherwise provision the worker's access to the evaluator's derivation closure and set the actual origin and target selectors.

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

### Check worker eligibility before granting
%%%
tag := "queue-eligibility-deployment"
%%%

To withhold incompatible realization offers before placement, add `realizationEligibility` to a named queue's configuration. Include one entry per `realizationWorkers` route and match its claimant, host and port. Use distinct endpoints. Copy the profile key, origin and target store selectors, logical store directory and supported systems from the worker's launch scope. For example, a queue with one worker can use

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

Supply absolute tool paths on the scheduler host. Each `metadataStore` must provide a trusted view of the selected derivation through `nix derivation show`. Omitting it or setting it to null uses the scope's origin selector from the scheduler host. Identical selectors such as `local` on two hosts can name different stores. If the scheduler cannot see a worker's private origin, point it at a replica with the same derivation. This check never stages inputs.

Each {bpref "batch-derivation-reads"}[offer batch] can reuse parsed derivation documents. Keep the trusted source and its physical store binding stable for the whole batch. The scheduler retains up to 256 documents totaling at most 8 MiB of original UTF-8 JSON. Larger documents still undergo validation. These limits govern reuse. Bound response size and latency separately.

The {bpref "bounded-registration-pages"}[registration page size] `registrationPageSize` limits new rows per scan. Budget separately for all alternatives and replay. Eligibility checks precede the planner’s capacity decision and the `workerLocality` deadline. Even with a small `workerLocality.maxOffers`, a stalled metadata provider can delay unrelated requests on the same loop.

Enable the policy on every issuer before relying on it. Older binaries can ignore the setting. A failed query or an unsupported system withholds the affected offer. The {bpref "named-realization-eligibility"}[system check] does not replace the worker's own preparation or identify an interchangeable worker after a grant.

### Show the winning worker’s output

To see the {bpref "scheduled-worker-result"}[worker's result] for a successful build, optionally copy the `realizationWorkers` array into the gateway's `remote.namedQueue` under the name `resultWorkers`. Add this field alongside the evaluator placement or roster.

```
"resultWorkers": [{"claimant":"19","host":"127.0.0.1","port":50070,"timeoutMs":500}]
```

Configure one trusted endpoint per claimant you want to observe. Preserve the ledger, worker scope and routing to the same protected worker. For each jobset detail request, optional worker calls share one second across all selections. A route's `timeoutMs` can shorten its call. This budget excludes any guarantee on database or page latency.

The gateway asks the winning worker for the exact assignment. A matching result supplies `outputPath` even if evaluation left the path unknown. The page labels it as a worker observation. The path belongs to that worker's target store. A cached success can outlive the stored bytes. A timeout, inaccessible worker or restart that loses the binding can leave only the original report and successful status. Neither observation establishes live availability or publication.

### Initialize the ledger and run the scheduler loops
%%%
tag := "queue-loops-deployment"
%%%

Initialize the ledger with `nix run .#hydra-scheduler -- reconcile ./queue.json --once`. For a worker with local ledger access set `ledger.backend` to `named-sqlite`, `ledger.database` to the ledger path, `ledger.claimant` to `"19"` and `ledger.durableLaunches` to `true`. Copy the queue's pool and limits into `ledger` and omit `slots`. Configure a `launchScopes` entry with key `build`, both store selectors, the matching store directory and the supported systems. Keep the selected profile, store bindings, charges, routes and claimants available for outstanding grants.

To use `managedNix` and `launchScopes[].derivationCache` in this example, change the selection's `originStore`, the placement's `targetStore` and both worker scope selectors to `local`. The worker configuration selects the cache URL. The {ref "producer-cache-deployment"}[managed evaluator publisher] can populate the corresponding directory on the evaluator host. A cache miss neither releases the charged realization grant nor consumes launch permission. After publication, retry `execute-realizations` for the same grant. Allow for Nix's negative cache lifetime. An interrupted transfer may leave partial inputs, so the worker repeats verification on retry.

For {ref "local-hydra-deployment"}[supervised scheduling], the launcher runs the three commands below. For separate supervision, start the web, evaluator and realization worker apps as above and run these commands independently. For short-lived processes, append `--once` to each command and repeat all three. One pass can end before a newly registered request receives a grant.

```
nix run .#hydra-scheduler -- reconcile ./queue.json
nix run .#hydra-scheduler -- execute-evaluations ./queue.json
nix run .#hydra-scheduler -- execute-realizations ./queue.json
```

The {bpref "headless-named-evaluation-consumer"}[evaluation consumer] advances held attempts and independently reads one report page per visited grant, even after capacity release. It registers each selected positive before checkpointing the page. The ledger fixes the selection rules at first use. Before switching providers, plan for both profiles in the initial rules and provision the corresponding evaluator routes. Retain the journals through consumption. `materialization.reportPage` accepts 1 through 256. The two execution commands accept `evaluationBatch` and `realizationBatch` respectively, each 1 through 32 with default 8. Both route types accept `timeoutMs`.

### Release capacity after execution
%%%
tag := "queue-settlement-deployment"
%%%

Here evaluation and realization each charge one of two units. With a maximum of one, realization waits for evaluator settlement even after registration. A terminal status alone can leave capacity charged.

For direct execution, set `trustDirectSuccess` on an evaluator route or in the realization worker's `ledger` only when a successful return covers all work charged to that occurrence, including descendants and delegated builds. Both switches default to false. With the default settings, even successful direct runs can exhaust this pool. Losing contact after a direct launch claim can leave the charge in place without permission to relaunch. Managed execution requires its own whole-attempt evidence. Omit direct trust with `managedNix` and follow its prepared local store requirements.

By default a managed worker can release capacity after a verified failed command while the request stays pending. Set `ledger.terminalJoinedFailure` to `true` only on a status-only `named-sqlite` worker with `managedNix`, durable launches and the assigned claimant. All workers sharing the protected execution boundary must agree on this policy. The recovery sweep can then mark that claimant's current assignment failed when the retained record confirms that the exact command finished with a nonzero exit code, including infrastructure failures. A timeout, missing reply or evidence of quiescence alone cannot justify failure. An uncertain decision keeps the charge for reconciliation. The RPC timeout sets no deadline for recovery.

### Offering a choice of evaluator journals
%%%
tag := "evaluation-alternatives"
%%%

For each trigger the jobset still chooses one provider. To let the scheduler choose *where* it runs, replace `remote.namedQueue.evaluationPlacement` with a nonempty `evaluationPlacements` array. Each entry adds an `authority` to the single placement fields. Supply a distinct {ref "journal-provisioning"}[provisioned journal identity], worker label and grant operation per entry. Give each a positive demand that fits the pool. Separate resource names and limits let the planner choose another journal when the preferred one is full.

List each endpoint once across `remote.evaluator` and `remote.retainedEvaluators`. Match its authority, host, port and placement claimant in the queue's `evaluators` and set `enablePrelaunch` to `true`. Every offered evaluator must serve the same profile with the same executable, arguments and source binding. Keep inputs stable and available on all of them. Configure the two providers as separate jobset profiles if you want to compare them. The alternatives do not split evaluation into shards or switch providers after registration.

Before the first report sweep, configure `materialization.selections` for every eligible authority and profile. The ledger pins the rules, so adding a journal to an active roster cannot by itself extend that policy. To offer a separate choice of builder, list compatible `placements` in each rule and route their claimants in `realizationWorkers`. All workers must use the same protected ledger, directly or through a {ref "named-authority-deployment"}[claimant's authority]. The {ref "named-competition-check"}[placement check] exercises both choices.

Registration preserves the ordered roster, profile, operation token and selections. The page stays pending until the gateway observes an {bpref "scheduled-evaluator-selection"}[original grant]. That grant selects the {bpref "scheduled-journal-route"}[journal to read], including after release. Keep the original routes, profiles and histories available for outstanding work and replay. Changing preferences cannot move an accepted run to a different journal.

## Scheduler reports
%%%
tag := "scheduler-reports-deployment"
%%%

Set `reportAuthority` to a nonempty label for the logical grant authority to stream {bpref "scheduler-admission-reporting"}[placement and admission events]. This mode replaces the compact grant lines on stdout with versioned JSON Lines. Diagnostics remain on stderr. Keep the authority label stable across schedulers sharing the ledger. Join events by `authority`, `pool`, `request`, `generation`, and `operation`. Each scheduler process also labels its session, sweeps, and planning batches within a sweep. Events omit the raw worker descriptors, claimant identities, and error messages.

A version 1 `planning` event can include the {bpref "phase-advice-effect"}[comparison result] in `phaseAdvice`. Look for `status` equal to `proposed` and a nonempty `selections` array. The field is absent for an empty selection, failed planning or failed binding, and when no comparison is configured. The command accepts a `forecast` file, a `recordingForecast` manifest, {bpref "queue-locality-forecast"}[transfer estimates] in `localityForecast` or {ref "worker-locality-deployment"}[live observations] with `workerLocality`. Callers of the Lean library can instead supply a {bpref "scoped-load-observation"}[live comparison] to the queue. Choose at most one comparison input. Each sets local `mode` to `forecastConfigured`. With no comparison, local planning reports `inline`. The `remote` mode covers external planning with or without a comparison.

* `unavailable` covers a missing input or second plan, incomplete estimates, timeouts and rejected transport replies. A proposed move can also give this result despite complete readings if the sum of the offer scores fails to decrease or `perStore` finds a tie or increase.
* `declined` means a second plan failed validation or restoration, for example by changing the order of work.
* `preserved` means the accepted comparison restored the same placement after removing forecast charges.
* `changed` means the accepted comparison changed at least one placement. A different alternative on the same machine counts. Neither `changed` nor `forecastConfigured` identifies the accounting mode or proves a group call occurred. A move between singletons can pass without one.

The field describes the batch. The event's `elapsedMs` covers planning, any comparison and local validation. The reported selections carry the final proposed placements and original hard charges. Check separate `admission` events for actual grants. A change alone cannot establish that the forecast caused it or that execution became faster.

## Recover an evaluation attempt
%%%
tag := "queue-recovery-deployment"
%%%

First identify the current grant and the journal that owns its attempt. For an unused attempt, check whether a late start can still win. For an interrupted producer, preserve the predecessor’s evidence when authorizing a replacement.

### Sealing an unused evaluator attempt

Use {ref "journal-provisioning"}[a protected evaluator route] and a headless named queue whose designated controllers can supersede an evaluation grant. A scheduled browser run can use the protected route for its original grant. The gateway follows that grant and its citations. It does not support installing a successor for the browser run.

Give one allocator exclusive control of the journal's attempt namespace. Assign a distinct attempt to every grant, including grants under other keys and future replacements. Distinct authority names must identify disjoint journals. All controllers must share one protected ledger with immutable grant receipts and strictly increasing assignments. Preserve the original profile, executable, operation token, journal binding, terminal outcome and receipt provenance through recovery. Fence former writers before replacing either authority.

Run `nix run .#hydra-scheduler -- execute-evaluations ./queue.json` continuously or repeat it with `--once`. The {bpref "prelaunch-dispatch"}[consumer] checks the exact original grant and route. When the attempt is absent or carries the reserved cancellation marker, the ledger checks together that the old assignment remains held and a different operation won a later assignment for the same request and generation. The consumer rejects a winner sharing the old journal attempt.

The worker races a delayed Start by binding and sealing the unused attempt atomically. After a lost reply, retry against the same journal. The consumer requires a created or replayed {bpref "prelaunch-receipt"}[receipt]. It rereads the matching zero-report terminal without a producer join and verifies that the ledger rejects the old assignment as stale before releasing its charge.

An ordinary begin can win even if its producer never launches. A preparation failure can leave the same terminal marker without a winning receipt. Such a hold can remain charged indefinitely. A running producer still needs independent evidence that all its work has stopped.

### Replacing an interrupted headless evaluation

Use the {bpref "evaluation-replacement-command"}[replacement command] when the original grant is still current and charged, its attributed journal is open, and an operator has authorized another producer. An open journal does not prove that the first producer stopped. If both attempts could run, the deployment must tolerate their overlap. Assign positive demand to every resource whose use must be bounded and keep enough capacity for both full demands.

Use the same initialized named queue configuration as `execute-evaluations`, including the absolute `registrations` path linked to this ledger and the {ref "journal-provisioning"}[protected route]. The command refuses a registry pinned to a browser queue or an enrollment containing `evaluationPlacement`, `evaluationPlacements` or `selections`. Omitting the report sweep from the configuration does not remove these restrictions.

Save the following fields together in `replacement.json` before submitting the request.

* Copy `request`, `generation`, `operation`, `claimant`, `expected`, `descriptor` and `assignment` from the exact old grant. Use JSON integers for the identities and `null` for an absent expected assignment. For example, a route configured with `"claimant":"17"` supplies `"claimant":17` in this request. Keep the complete descriptor string, including its outer resource binding.
* Choose a higher unused `nextAttempt` in the same invocation and a fresh grant operation `nextOperation`. Supply both as JSON integers. Allocate a new `nextToken` as an array of 32 byte values. Coordinate these identities across every writer.

```
nix run .#hydra-scheduler -- replace-evaluation ./queue.json ./replacement.json
nix run .#hydra-scheduler -- execute-evaluations ./queue.json --once
```

The first command separately observes the open predecessor and the unused successor. The ledger compares the pending assignment and reserves the new charge. The claimant, authority, profile binding and demand stay fixed. The command prints the successor assignment. After a lost reply, retry the unchanged request to recover that receipt. It may already be historical. The second command advances a bounded page of held grants. Repeat the sweep to drive Start and settlement.

The old reports and hold survive replacement. The automatic report sweep follows first grants only. It does not register builds from successor reports. Use a separate reader for the new attempt. Browser runs cannot use this command to change their producer.

## Proposed ad hoc build RPCs

Hydra does not serve these methods. The schema in `examples/headless/proposal/build_ingress.proto` illustrates a gRPC adapter for the {ref "external-realization-ingress"}[proposed submission interface] with two unary calls. The service would need to enforce message size limits and check that the manifest digest is exactly 32 bytes. See `submit.json` and `observed.json` in the same directory for a submission and a later observation.

* `BuildIngress.Submit` would take a scoped caller token and an immutable build specification. After commitment an exact retry would return the same registration receipt and key. Reusing the token for a different destination would conflict. Registration alone grants no capacity.
* `BuildIngress.Observe` would take that token and an optional expected key, so CI could recover after a lost reply. It would report assignment, decision and charge separately. Even after build success a destination check could confirm a missing output. If the check cannot run, availability remains unknown.

Both calls would require an authorized caller and the same protected registration history. An RPC timeout would establish neither refusal nor absence.

Compare requests by their validated fields, including the presence of optional values. Protobuf encodings of the same request can differ. In this example, `rejected` means the call failed before binding, `exhausted` records a definitive allocation failure for a bound request and `pending` means registration remains unconfirmed. Read failures cannot establish absence. A charge observation covers only the assignment it identifies. Observations can come from different reads.

For example, CI could publish the derivation and its inputs to a configured source, then submit a request for `dev` with a logical cache destination. The service would resolve the allowed worker profiles. The reconciler would ask the planner for a placement and reserve capacity. A worker would obtain launch permission and run Nix. A publisher would then verify delivery independently. Only the references and observations need to cross the submission interface.

# Realization workers and outputs
%%%
tag := "realization-worker-deployment"
%%%

The gateway can select a {ref "worker-stores-deployment"}[store endpoint] directly. To assign builds through the {ref "named-queue-deployment"}[named queue], run a worker with access to its ledger or use a {ref "named-authority-deployment"}[direct worker on another host]. To keep an output after a managed build, configure {ref "named-retention-deployment"}[retention] before relying on the result.

## Worker store endpoints
%%%
tag := "worker-stores-deployment"
%%%

The ordinary `hydra`, `hydra-web`, and `hydra-realization-worker` packages use stock Nix. Remote evaluator and worker control uses native Lean gRPC regardless of how the stores exchange artifacts. Stage inputs at the worker before dispatch or configure a managed worker or a {ref "named-authority-deployment"}[direct named worker] to fetch a published derivation closure before launch. With the status-only gateway, copy the resulting output to a separately configured destination through a stock Nix operation.

A web configuration can supply a `workers` array. Each entry names a worker, its store endpoint, the supported `systems`, and its number of `slots`. The controller stages each accepted derivation's closure from the configured source store to its assigned worker's store, delegates the selected output to Nix, and checks that output at the worker. The pool limits work assigned within one gateway process. Publication elsewhere and reservation across gateway processes have separate contracts.

For {bpref "direct-gateway-placement"}[process-local placement], start the scheduler using `nix run .#hydra-scheduler -- 127.0.0.1:50061` and add a top-level `realizationPlanner` field alongside `workers`.

```
"realizationPlanner": { "host": "127.0.0.1", "port": 50061, "timeoutMs": 5000 }
```

The endpoint accepts a numeric IPv4 address or `localhost` and uses native gRPC over h2c. The timeout defaults to 10 seconds when omitted. Omit `realizationPlanner` to select the built-in finite planner. If the configured planner defers or fails, the gateway reports an unsuccessful local build with the placement diagnostic and issues no worker call. The option applies only to direct `workers` placement in a process-local gateway. The durable `remote` gateway requires a recoverable worker route for each grant and refuses this option.

To configure a `grpc://` Nix store, use `nix run .#hydra-web-grpc-store -- ./gateway.json`. The `jobset-distribution` VM test passed with that store client and `nix-grpc-store-server` on two worker guests. It staged two derivations through `AddMultipleToStore` and realized them through `BuildDerivation` on different workers while evaluation remained open. The web UI reported each selected output and its worker. The fixture checked each selected output and dependency closure there and checked absence of that output at the controller and the other worker. Run the fixture with `nix build -L .#checks.x86_64-linux.jobset-distribution`.

## Realization worker app

Run `nix run .#hydra-realization-worker -- ./worker.json` to serve the Lean realization control protocol over native gRPC. An optional IPv4 `HOST:PORT` overrides `127.0.0.1:50070`. Choose a SQLite or PostgreSQL slot ledger, a {ref "named-queue-deployment"}[named SQLite ledger] or a {ref "named-authority-deployment"}[remote named authority]. Fixed profiles supply `originStore`, `targetStore`, `derivationPath`, and `outputName`. Requests name a held profile and the grant that authorizes it. The service exposes binding, start, observation, revocation, completion, quiescence, and settlement. It delegates realization and closure inspection to Nix.

Upgrade the controller and worker together. Custom peers must match the generated protobuf encoding exactly for completion requests and replies. Every completion reply now echoes the submitted derivation, output name and path in field 6, including unsuccessful replies. Upgrading only one side can leave the caller without confirmation even when the worker committed the decision. Once both sides agree, retry the exact command with the original dispatch, scope and evidence. A missing confirmation authorizes neither another launch nor a release.

Use the default worker app for a prepared local store, including a store staged from a stock Nix binary cache. Select `nix run .#hydra-realization-worker-grpc-store -- ./worker.json` if the worker itself uses a `grpc://` Nix store. The managed execution boundary uses the worker's local Nix even when the additional store client is installed.

For fresh derivations, configure a `launchScopes` array alongside or in place of `profiles`. Each scope supplies `key`, `originStore`, `targetStore`, `systems`, and optional `storeDir` whose default is `/nix/store`. Give each scope a distinct key in its reservation authority and preserve the physical store bindings across replacement. Enable `ledger.durableLaunches` on the process that opens the ledger. The controller writes an exact version 1 descriptor into the grant with the scope key, origin selector, target selector, store directory, derivation and output name. Supply a specific `outputPath` when discovery established it. An absent path leaves it to the checked realization observation. Changing the derivation therefore requires a new grant and does not change the worker configuration.

The worker checks the selected graph and required system from that origin before consuming a fresh launch permission. An unavailable or ineligible graph leaves the grant unused. The caller can retry the current grant or retire it through worker control. Query the worker for checked build evidence before recording success. The gateway's direct status-only worker route uses fixed profiles. The {bpref "web-dynamic-worker-realization"}[evidenced SQLite route] also recovers an output path that evaluation left unknown. Both launch policies support the managed worker's prepared-local-store restriction. See {bpref "fresh-scoped-worker-start"}[scoped worker admission].

### Protect launch permissions across restarts

Where fixed profiles allow `ledger.durableLaunches` to be off, route every command for an assignment to one worker process through settlement. Two independent caches on the same ledger can both launch that assignment, or one can revoke the assignment and release the hold for the other's active work. After a crash, keep uncertain work charged. A restarted worker has a fresh cache.

Before allowing overlapping workers or recovery across restarts, enable the {bpref "durable-worker-launch-permission"}[durable launch journal]. Set `ledger.durableLaunches = true` on every worker, even for a fixed SQLite gateway route. Do this before the first grant or drain all untracked work and fence the old launchers first. Keep the same journal, reservation history and profile bindings across replicas and restarts. Consumed permits remain charged on replacement. Lost contact supplies no evidence that a Nix daemon or external builder has stopped.

The journal guards launch permission but worker observations can still differ. If worker B binds before worker A starts and A's reply is lost, B can report pending even after A commits success. B cannot use that stale entry to repeat the launch or release A's hold. For live progress, query A. For managed recovery, bind the assignment on a fresh worker with the same execution boundary. See the {bpref "controller-worker-trace-refinement"}[worker history obligation].

Protect the {bpref "worker-ledger-continuity"}[SQLite reservation history] from the first open through replacement. Each reservation namespace acquires its own random identity when the adapter first creates its lineage table. Keep that table and the rest of the database together. An empty lineage table blocks reopening. An independently initialized database with identical grants fails the identity check on an open handle. A copied database carries the same identity, so exclude writable copies and stale writers.

Use the pinned SQLite shell for every participant, including detached executors. Before substituting another build, run `python3 lean-tests/SQLiteTransactions.py /absolute/path/to/sqlite3` in the pinned development environment. Require the shell to roll back earlier writes in a failed batch, both for a command argument and for a single line on standard input. An error exit alone gives insufficient evidence. The runtime does not run this probe.

### Configure managed builds and staging

For {bpref "managed-local-nix-execution"}[managed local realization], provision a private persistent parent on a Linux systemd host and run `nix run .#hydra-realization-worker -- --init-managed-nix /var/lib/hydra/executions` once. Set `managedNix.directory` to that directory and `ledger.durableLaunches` to true. The app supplies pinned local Nix and `systemd-run` executables, and `managedNix.systemdRun` accepts an absolute path override. The worker needs permission to start system services. Configure the `nixbld` group and use `local` for both store selectors. By default, prepare the derivations and required inputs in `/nix/store` before admission. Preserve the boundary directory and profile bindings across worker replacement. Each boundary describes the local executor on its own host. Builds run without external delegation.

Keep every worker and delayed executor for a dispatch on one {bpref "managed-nix-retirement"}[decision history]. Two paths to the same protected directory can share that history. Copying the identity files into a second directory can let one worker record prevention while another executor enters the original directory. Preserve the journal and boundary together and fence old launch routes before moving them.

For floating content-addressed outputs, enable `ca-derivations` in the Nix configurations used to evaluate, transfer and inspect those derivations on both hosts. On NixOS, add `"ca-derivations"` to `nix.settings.experimental-features`. The worker must be able to inspect the selected declaration before building. Its {bpref "managed-nix-floating-selection"}[managed helper] enables `nix-command ca-derivations` for a checked floating declaration and only `nix-command` otherwise. A missing path alone cannot select this mode. Keep the original report unchanged and use the joined build result to identify the learned path.

Only a managed `named-sqlite` worker can protect the selected result from garbage collection until {ref "named-retention-deployment"}[local retention] takes over. To opt in, drain old workers, upgrade the worker and detached helpers together and set `managedNix.retentionDirectory` to the absolute path of a private, persistent registry before launch.

```
"managedNix": {
  "directory": "/var/lib/hydra/executions",
  "retentionDirectory": "/var/lib/hydra/retention"
}
```

Omit `retentionDirectory` for the original unprotected mode. The worker rejects a null path and unknown fields in `managedNix`. Recovery requires the same protection setting that recorded the success. Preserve the local Nix tools and both directories across restarts.

The managed worker creates `ledger.json` by hard link on first binding. Preserve it alongside `boundary.json`, the decisions and the quiescence records. For SQLite it binds the directory to the reservation namespace and history. A detached executor can only verify an existing binding. A directory with `.decision` or `.quiescence` records but no `ledger.json` cannot be adopted. For an upgrade from that layout, drain and reconcile prior work under the original deployment, fence old executors and provision a fresh boundary for new work. Keep the original records. Never fabricate a binding for old decisions.

For jobsets with fresh derivations, a managed worker can stage inputs on demand. Set `derivationCache` on the worker's `launchScopes` entry, for example `"derivationCache":"https://cache.example.org"`. The cache URL must begin with `https://`, `http://` or `file://` and omit query options and fragments. Keep both store selectors set to `local` and `storeDir` set to `/nix/store`. Configure Nix on the worker to trust the cache signer. Use the {ref "producer-cache-deployment"}[managed evaluator publisher] or arrange a separate signed copy of the reported derivation and its closure with `nix copy --derivation`.

Before claiming launch permission, the worker observes the reported derivation in the configured cache, copies the closure with Nix and checks the source and destination metadata against that observation. It then checks the local derivation graph, selected output and required system. The operator must establish that the cache serves the evaluator's intended closure and keep the inputs available through execution. This check provides no independent evidence of what the evaluator's store held earlier.

### Connect the worker ledger and recover held work

For a local SQLite ledger, set `ledger.database` to its absolute path. For a {bpref "postgres-managed-worker-launches"}[fixed PostgreSQL writer], set `ledger.backend` to `"postgres"` and configure `ledger.postgres.service` and `ledger.postgres.serviceFile`. The absolute service file identifies a single writer and supplies its host, port, database, role, and transport settings. All workers for the pool use the same database, `ledger.pool`, and `ledger.slots`.

For PostgreSQL, `ledger.json` records the absence of a SQLite identity. It cannot distinguish two PostgreSQL writers. Reserve the directory for one pool and one continuous history across restarts and promotions. Enforce exclusive writer access externally and fence obsolete routes before a replacement can serve.

Keep the service file and any libpq `passfile` at protected paths accessible to the supervisor and detached service after the supervisor stops. Keep passwords out of worker configuration, arguments, and inherited environment variables. The supervisor and detached executor select the service explicitly. Preserve that binding while calls remain outstanding. Moving the writer requires the {bpref "postgres-worker-launch-refinement"}[promotion correspondence].

The worker {bpref "scoped-worker-recovery-sweep"}[revisits the held scope in bounded pages] from startup onward. An active or uncertain occurrence remains charged. The worker can release a retired, superseded, or resolved hold once the authority and exact quiescence observation become available. The managed local executor {bpref "managed-nix-result-recovery"}[retains a checked build transcript] for successful work. A replacement can report that result through worker control. The sweep can also retire {bpref "managed-nix-joined-failure"}[joined Nix command failures] and recover their capacity while the logical generation remains pending. Within an already bound directory, compatible older records may supply only quiescence. Host-loss recovery and current artifact availability have separate guarantees.

The `realization-worker-grpc` VM check drives the standalone worker over native Lean gRPC from a separate guest. The worker fetches signed inputs from a gRPC store, realizes the named output through its local Nix daemon, and replays the same guarded completion. A started attempt remains held without a whole-attempt quiescence observation. A separate loopback test races two starts and checks refusal of changed completion evidence and settlement of a revoked attempt that never started.

### Use a worker from the gateway

For {bpref "web-native-worker-realization"}[native realization from the web gateway], configure an unused registry and `remote.reservations`. Set `remote.realizationWorker` with the worker's `name`, IPv4 `host`, `port`, and `profiles`. Each profile specifies its worker `key`, `derivationPath`, `outputName`, and expected `outputPath`. Its `originStore` defaults to `tools.store`. Specify `targetStore` to bind the expected build store as well. The worker profile must match these fields and the store directory. Provision the inputs at the store named by the worker profile. The fixed route serves single-evaluator jobsets with status-only completion.

With SQLite, the gateway and worker share the protected database, pool, and slot limit. With a fixed PostgreSQL writer, set `remote.registry.backend` to `"postgres"` and set `remote.registry.postgres.service` and `remote.registry.postgres.serviceFile`. Every gateway connects to one common registration database and agrees on the worker route, pool, and quota. The worker and its detached executor use their corresponding libpq target for the same database and pool. Start the worker with `ledger.durableLaunches = true` and the managed execution scope for PostgreSQL.

For {bpref "web-dynamic-worker-realization"}[fresh derivations with recoverable observed paths], start with an unused SQLite registry. Replace the gateway's `remote.realizationWorker.profiles` with `dynamicScope` containing `key`, `originStore`, `targetStore`, and `systems`. The origin must match `tools.store`. On the worker, supply a matching `launchScopes` entry with `storeDir` matching `tools.storeDir`, omit `profiles`, and set both `ledger.durableLaunches` and `ledger.evidencedResults` to `true`. Use the same database, pool, and slot limit on both sides. Preserve the fixed endpoint and exact scope on restart. The gateway activates a separate evidenced authority before the worker accepts calls. This deployment serves a single evaluator and uses the worker's checked historical receipt for successful outputs.

For {bpref "native-retained-publication"}[automatic publication] on this dynamic SQLite route, set `remote.realizationWorker.publication` before accepting work. Keep `remote.reservations` and omit `remote.publication`. Give the gateway access to the worker’s target store as `sourceStore` and preserve the output closure there until delivery. Set a `destination` label, a local receiving `store`, an absolute protected `rootDirectory` for GC roots and a distinct unsigned 64-bit `authority` for each publication registry sharing the directory. The {ref "managed-publication-checks"}[recovery test] uses two stores on one host.

The registry binds the completion policy and exact native worker configuration before accepting work. The service file paths and roles can differ across hosts. Their configuration must keep all participants on the same protected writer. A stale or redirected service file pointing at a different writer can break that assumption. The fixed-writer gateway has no route fence for promotion. Artifact retention and cross-host execution-boundary recovery have their own requirements.

For a SQLite gateway, set `remote.realizationWorker.movableEndpoint` to `true` to allow its IPv4 address and port to change. Keep the same worker ledger, profile configuration, and execution boundary, and enable `ledger.durableLaunches` on the worker. To upgrade a previously address-bound registry, deploy the updated worker and restart the gateway with this option and `previousEndpoint` containing that registry's former `host` and `port`. The transaction compares the full previous policy before writing the scope. An exact retry preserves the original scope and grant records. Once the upgrade succeeds, remove `previousEndpoint` and point later gateways at the current address.

This {bpref "movable-native-worker-endpoint"}[scoped worker route] keeps the same logical worker and protected reservation history. A different ledger or claimant is refused before launch. Moving a physical execution to another host requires recovery or transfer of the execution boundary. PostgreSQL and native worker fleets continue to use their currently supported route policies.

### Routed PostgreSQL gateway and worker
%%%
tag := "routed-realization-deployment"
%%%

Provision the direct PostgreSQL pair and its initial route before starting either app. Use `remote.registry.backend = "postgres"` in the gateway and `ledger.backend = "postgres"` in the worker. Supply the same logical route in `remote.registry.postgresRoute` and `ledger.postgresRoute`. Give each detached executor access to the same provider and writer services as its worker supervisor.

```
{
  "database": "/var/lib/hydra/route.sqlite",
  "scope": "ci-authority",
  "writers": [
    { "writer": "primary", "service": "ci-primary", "serviceFile": "/etc/hydra/pg_service.conf" },
    { "writer": "standby", "service": "ci-standby", "serviceFile": "/etc/hydra/pg_service.conf" }
  ]
}
```

For a retained local SQLite route, use the shown `database` field and give every process access to the same independently durable file. The apps supply SQLite and accept an absolute `sqlite` override in the route object.

For an independent PostgreSQL route authority, replace the outer `database` field with a `postgres` object. The two identifiers below illustrate the required fields. Obtain the actual identifier for each cluster from `SELECT system_identifier FROM pg_control_system()`.

```
"postgres": {
  "service": "ci-routes",
  "serviceFile": "/etc/hydra/pg_service.conf",
  "database": "hydra_routes",
  "systemId": 1,
  "dataSystemId": 2
}
```

Use the same logical provider object as `routeAuthority` in the promotion plan. Invoke `nix run .#hydra-postgres-promote -- provision PLAN_JSON` and `nix run .#hydra-postgres-promote -- promote PLAN_JSON` with this provider. Use a distinct route cluster so the route remains readable when the data writer is down. The route reader and data application roles need permission to observe their cluster identifiers. Physical replication retains these identifiers across role changes. The configured route service must preserve its own acknowledged history and fence its former writers. Neither the service name nor the cluster identifier establishes these guarantees.

The scope and writer names match the promotion plan. Each service points to its named PostgreSQL instance using application credentials. Data application roles need access to their tables and the gate's `hydra_authority_gate` schema and permission to execute `admit`. The promoter needs the route migration and write operations alongside its data administrator access.

Use a fresh routed registry and pool. The worker requires durable launches and the managed local Nix boundary. The gateway requires the native worker and shared reservations described above. The retained pool binding refuses a fixed connection, a different routing scope, or a different external route authority. An existing local pool needs an explicit migration to move its binding. During a route outage, registration and worker state remain unavailable until the new gate opens. A detached executor with a consumed launch claim retries pending-route observations for up to sixty seconds. If it cannot recover the exact claim, the hold remains charged. The evaluator keeps its own journal and the build keeps its own worker-local execution boundary. See the {bpref "postgres-worker-launch-refinement"}[remaining correspondence obligations].

The {bpref "web-routed-worker-realization"}[routed gateway composition] covers the native status-only worker route with a single evaluator per run.

## Running a direct worker on another host
%%%
tag := "named-authority-deployment"
%%%

After initializing the {ref "named-queue-deployment"}[scheduled queue], run one authority listener per claimant beside the ledger. The scheduler and gateway still open their local files. The direct worker uses protobuf over gRPC for {bpref "named-direct-authority"}[launch permission] and {bpref "named-direct-completion"}[completion]. The listeners use cleartext HTTP/2. Protect both directions with authenticated transport outside the apps. Restrict the authority to the trusted worker for that claimant and disable request replay and response caching.

Read the history and scope on the ledger host after `reconcile --once` initializes the named queue. Use the exact queue configuration. This read checks the named pool, limits, registration binding and any retained source pin. Keep the database paths stable and protected during both reads and subsequent use. SQLite may create WAL sidecar files. This command neither initializes the queue nor enrolls workers.

```
nix run .#hydra-scheduler -- named-pins ./queue.json
```

Substitute the returned lowercase hexadecimal strings for `HISTORY` and `SCOPE` below. Preserve these pins across restarts. A copy of the ledger has the same pins, so keep a single writable history.

On the ledger host, save `authority.json` with the queue's pool and limits. Replace the example addresses with protected interfaces.

```
{
  "history":"HISTORY", "scope":"SCOPE",
  "ledger":{
    "backend":"named-sqlite", "database":"/var/lib/hydra-scheduler/ledger.sqlite",
    "pool":"ci", "resourceLimits":[{"name":"jobs","maximum":2}],
    "claimant":"19", "durableLaunches":true
  }
}
```

Run `nix run .#hydra-realization-worker -- --serve-named-authority ./authority.json 192.0.2.1:50075`. On the worker host save `worker.json` with the same pins and claimant. Match the systems and store selectors to the placement and provision access to the derivation closure.

```
{
  "namedAuthority":{
    "host":"192.0.2.1", "port":50075, "timeoutMs":10000,
    "history":"HISTORY", "scope":"SCOPE", "claimant":"19"
  },
  "launchScopes":[{"key":"build", "originStore":"daemon",
                   "targetStore":"daemon", "systems":["x86_64-linux"]}]
}
```

Run `nix run .#hydra-realization-worker -- ./worker.json 192.0.2.2:50070`. Route claimant `"19"` to this worker in `realizationWorkers` and any `resultWorkers`. The optional `timeoutMs` defaults to 10000 per authority call. If a launch claim commits and its reply is lost, the grant can remain charged even though the worker never started the build. A timeout grants no permission to start again.

Set `namedAuthority.trustDirectSuccess` only when success covers {ref "queue-settlement-deployment"}[the whole attempt], including descendants and delegated builds. It defaults to false, so even a successful decision can leave capacity charged indefinitely. Omit `ledger` and `managedNix` on this direct worker. Managed supervision and {ref "named-retention-deployment"}[retention] still require their separate local configuration. Drain outstanding grants and fence the previous worker before changing execution modes. The direct authority cannot take over an active managed attempt.

### Fetch inputs before claiming a launch

To use the {ref "producer-cache-deployment"}[evaluator’s published cache], add `"derivationCache":"https://cache.example.org/ci/"` to the worker’s launch scope. Direct `namedAuthority` workers accept an HTTP, HTTPS or file cache URL without query or fragment. Keep the cache URL out of the dispatch. Match the selection and placement with identical `originStore` and `targetStore` selectors. Use `local`, `local?root=/absolute/path`, `daemon` or `daemon?real=/absolute/path`. Match the logical store directory throughout. Configure trust for both the client and the receiving store. Omit the cache field for prepositioned inputs.

With a current assignment the worker can import missing paths before claiming the launch. It {bpref "nix-advertised-staging-trace"}[checks the advertised metadata] and verifies the entire receiving closure, including reused paths. It also checks the selected output and system. Protect the cache and establish that it advertises the evaluator’s intended closure. Keep the verified inputs available through the build.

A readable derivation can still have a missing input archive. After a failed staging attempt, repair the cache, allow for negative caching and retry `execute-realizations` for the same held grant. Partial imports can remain. Staging may repeat or race a gate change. Even a worker that eventually fails the {bpref "named-instance-claim"}[instance check] can fetch inputs. A successful transfer alone authorizes no build.

## Getting the output of a named build
%%%
tag := "named-build-output"
%%%

The Lean gateway reports Nix outputs. A tarball or a test report can travel inside one. The jobset pages do not expose the legacy product downloads, channels or build log viewer.

* *Worker store.* The {bpref "headless-named-realization-consumer"}[consumer] checks the worker result. The worker realizes the output in its target store. The queue does not automatically upload or retain it.
* *Scheduled web UI.* The evaluator can supply `reportedPath`. Opt into `resultWorkers` for the {bpref "scheduled-worker-result"}[winning worker’s `outputPath`]. Neither path proves current availability.
* *Worker retention.* After a successful managed `named-sqlite` build with a retired, quiescent claim, {ref "named-retention-deployment"}[`--retain-named`] roots the output locally and issues a receipt. The direct worker in the greeting example cannot issue one.
* *Another store.* Use {ref "named-receipt-deployment"}[`--receive-named`] after a separate cache upload, or {ref "named-delivery-deployment"}[`--deliver-named`] to coordinate a push and verification on a receiving host.

The separate {bpref "native-retained-publication"}[dynamic SQLite gateway] can publish outputs automatically.

Each row on a jobset page can reflect a different read. For a release that requires several outputs together, check the complete selection at one destination observation. The {bpref "named-output-set-transfer"}[transfer rule] explains which observations can be combined.

## Retaining a named result locally
%%%
tag := "named-retention-deployment"
%%%

After a successful managed realization with a retired, quiescent claim, run {bpref "named-worker-retention"}[local retention] on the worker host under the worker account. Use the original `named-sqlite` worker configuration with `managedNix`, durable launches and an absolute `ledger.database` path. Keep the same execution boundary, local store and Nix trust settings. Use one registry per execution boundary. Every caller of `--retain-named`, including concurrent retries, must supply the same absolute path. For protected builds this must match `managedNix.retentionDirectory`.

Prepare `grant.json` with exactly six string fields. Copy the winning grant's `request`, `generation`, `operation` and `assignment` as decimal strings. For `history` and `scope`, read `lower(hex(identity))` from the `singleton = 1` rows in the trusted ledger's `hydra_resource_reserved_lineage` and `hydra_resource_worker_scope` tables respectively.

```
nix run .#hydra-realization-worker -- --retain-named ./worker.json /var/lib/hydra/retention ./grant.json > retained.tmp &&
  mv retained.tmp retained.json
```

Retry the same command after a lost reply. Once the reference is known, require that binding on subsequent checks.

```
nix run .#hydra-realization-worker -- --retain-named ./worker.json /var/lib/hydra/retention ./grant.json "$(jq -r .reference retained.json)"
```

When `retentionDirectory` is configured, protection starts when Nix registers a provisional GC root under the execution directory during the build. Keep that directory and its links intact. An uncertain build can leave a root behind. The {bpref "named-output-handover"}[handover] removes the provisional link only after verifying the registry's replacement root for the same output. An interrupted handover can leave both roots. If the provisional link is gone, retry requires the exact active retention. Without protection, garbage collection can remove the output between build success and the first retention check.

The returned JSON describes the selected roots and their locally verified closure. Preserve one protected registry and its indirect root alongside the ledger and boundary through every retry. A recovered success alone cannot confirm current availability. This command leaves the grant unchanged. It does not update the jobset page or establish a copy at another destination.

## Receiving a named result at another destination
%%%
tag := "named-receipt-deployment"
%%%

Start with the complete `retained.json` from the managed worker above. The direct worker in the local comparison example cannot issue this receipt. On the worker, record the reference alongside the intended history, request, generation and selected output.

```
jq -er '.reference' retained.json > worker.reference
```

Send the authenticated receipt to the receiving host as `retained.json`. Supply `worker.reference` separately from the trusted job record. The reference identifies a registry binding and cannot authenticate arbitrary JSON. Preserve the receipt intact, including its tag, single selected root and complete closure. Make that closure available through a binary cache trusted by the receiving Nix installation. Configure trust in the cache signer there for input-addressed paths. Cache trust alone cannot establish which job produced the result.

On the receiving host, give the command permission to import into the local Nix store and register indirect roots. Use a private persistent registry at an absolute path outside the directories Nix scans recursively for roots. The {bpref "named-receipt-recovery"}[receiver] runs once without a worker service or access to the worker ledger. Replace the example cache URL with an HTTP, HTTPS or file URL without a query or fragment.

```
registry=/var/lib/hydra/received
cache=https://cache.example.org/hydra
workerRef=$(cat worker.reference)
nix run .#hydra-realization-worker -- --receive-named \
  "$registry" "$cache" retained.json "$workerRef" > received.tmp &&
  mv received.tmp received.json
```

For a new or pending binding, the receiver compares the advertised closure with the authenticated worker evidence and checks Nix trust. Nix can reuse local paths and fetch missing ones. The receiver verifies the entire local closure, including reused paths. A successful receipt does not show that all remote archives remain readable. The {bpref "named-receipt-transfer"}[check] covers each path's NAR hash, size and direct references before retention. Failure can leave unrooted paths. Retry an uncertain reply with the same inputs. An active binding can be recovered without contacting the cache. A missing root leaves a pending binding that the receive command can repair through the cache. A released binding fails. Preserve registry history, since losing a binding can make a retry look like a new import.

Keep the receiving reference from `received.json`. To check live retention even with the worker and cache offline, supply both references and the original worker receipt.

```
destinationRef=$(jq -er '.reference' received.json)
nix run .#hydra-realization-worker -- --observe-received \
  "$registry" retained.json "$workerRef" "$destinationRef"
```

This checks the current registration and closure locally without restoring a missing root. To {bpref "saved-receipt-recheck"}[check the saved receiving report] as well, use the complete file in place of the extracted reference.

```
nix run .#hydra-realization-worker -- --recheck-received \
  "$registry" retained.json "$workerRef" received.json
```

The command checks the decoded report against the worker evidence and registry directory, then observes the same reference locally. It returns a current observation. A different nonempty tag can pass the saved report check. Authenticate the original replies separately. Protect the receiving registry, root and store together. A single successful check cannot establish continuous retention or independence from worker failure. None of these commands changes job completion or releases the worker's root.

## Delivering one retained output with niks3
%%%
tag := "named-delivery-deployment"
%%%

Use this route when the worker should push a retained closure on request and a separate host should verify and root it. The operator starts one listener for one order and runs the {bpref "named-delivery-command"}[delivery command] on the worker. Choose this route or {ref "named-receipt-deployment"}[manual import] before the first delivery. The listener refuses an existing binding for this key without its own delivery record.

### Provision one order

* Start with {ref "named-retention-deployment"}[worker retention]. Keep the worker registry, root and bytes protected through confirmation. Both hosts use their own local `/nix/store`. Give the publisher read access to the worker’s local store and the receiver permission to import and register indirect roots. Use persistent filesystems with locking and atomic rename for both registries.
* Configure a signed niks3 cache. Trust its public key on the receiver. Install the publisher separately on the worker by absolute path. Give only the publisher upload access. The packaged worker supplies Nix. A publisher wrapper must provide paths for any other helpers.
* Protect the cleartext gRPC connection against eavesdropping and impersonation. Authenticate both peers externally. The {bpref "named-delivery-echo"}[reply check] correlates messages. The receiver name and directory alone cannot authenticate a host.

On each host prepare a private persistent directory such as `/var/lib/hydra/send-1`. On the worker put `grant.json` and the original `retained.json` there. Pin the worker reference separately in `worker.reference` from the trusted job record. Supply `dispatch.json` with the winning `claimant` as a decimal string and `descriptor` as the full original named capacity string. Check these against the intended job, revision and selected output. Equal output bytes cannot establish that association.

Use canonical decimal strings without leading zeros for the grant numbers and lowercase hexadecimal for the two 32-byte identities. The descriptor must specify both stores, target `local` and store directory `/nix/store`. Preserve its exact bytes even if it omitted the output path.

Choose a receiver identity and the canonical absolute path to its separate private registry. Assemble the order once with Python 3.

```
python3 - <<'PY'
from pathlib import Path
import json
base = Path("/var/lib/hydra/send-1")
def read(name):
    return json.loads((base / name).read_text())
order = read("grant.json")
dispatch = read("dispatch.json")
order.update(claimant=dispatch["claimant"], descriptor=dispatch["descriptor"],
             receiver="release", directory="/var/lib/hydra/received",
             source=(base / "worker.reference").read_text().rstrip("\n"),
             receipt=read("retained.json"))
with (base / "order.json").open("x") as output:
    json.dump(order, output)
PY
```

Provision that same authenticated `order.json` on the receiving host. Keep the original receipt including its observation tag. Do not regenerate the order on retry.

### Start the receiver and deliver

Replace the example addresses and paths. Run from matching checkouts on both hosts. On the receiver save `listener.json` beside the order. Use the cache’s read URL.

```
{"host":"192.0.2.30","port":50076,"maxBytes":4194304,
 "receiver":"release","directory":"/var/lib/hydra/received",
 "cache":"https://cache.example.org"}
```

```
d=/var/lib/hydra/send-1
nix run .#hydra-realization-worker -- --serve-named-receiver "$d/listener.json" "$d/order.json"
```

Wait for the listener to bind. It has no health probe. On the worker save `sender.json` beside the order. Here `directory` names the original worker retention registry.

```
{"host":"192.0.2.30","port":50076,"maxBytes":4194304,"deadlineMs":60000,
 "receiver":"release","directory":"/var/lib/hydra/retention",
 "publisher":"/run/current-system/sw/bin/niks3"}
```

Reserve an absolute acknowledgement path and its `.lock` and `.new` companions for this order on a filesystem supporting locking and atomic rename. Start with the acknowledgement absent.

```
d=/var/lib/hydra/send-1
export NIKS3_SERVER_URL=https://uploads.example.org
export NIKS3_AUTH_TOKEN_FILE=/run/credentials/niks3-token
nix run .#hydra-realization-worker -- --deliver-named "$d/sender.json" "$d/order.json" "$d/ack.json"
```

The {bpref "named-delivery-controller"}[controller] saves the order and probes first. Only a {bpref "named-receiver-probe"}[matching need for installation] triggers a live worker retention check and `niks3 push` of the selected path with `NIX_REMOTE=local`. After a successful push, the receiver checks again, imports missing paths, verifies the entire local closure including reused paths and retains it. The command prints the {bpref "named-delivery-confirmation"}[confirmed receiving report] on success.

### Recover and recheck

After an uncertain reply, repeat the same `--deliver-named` command. A push can repeat and an interrupted import can leave unrooted paths. Preserve both histories, including the receiver’s per-key `.delivery.json` record. Never roll either side back. A confirmed reference on either side restricts retries to observation. A released binding or a missing root after confirmation cannot be repaired by retrying.

Once `ack.json` holds a confirmed report, check current retention without uploading. Keep the receiver running.

```
d=/var/lib/hydra/send-1
nix run .#hydra-realization-worker -- --check-named-delivery "$d/sender.json" "$d/order.json" "$d/ack.json"
```

After outstanding calls finish, stop the foreground receiver with Ctrl+C. Restart it with the same order, registry and store before retrying.

Size `maxBytes` on both peers for each complete protobuf message, including the echoed request and receiving report. A timeout or oversized reply can follow a successful install. The deadline applies to each client call. Bound the publisher and receiver operations separately.

The {ref "scheduled-niks3-checks"}[test driver] supplies the order and schedules retries. The queue and web gateway do neither. Delivery does not change completion, release a root or prove future availability.

## Pausing a competing local build
%%%
tag := "cpu-arbitration-deployment"
%%%

CPU arbitration is off by default. Try it only on an isolated Linux host with two managed local Nix builds. One or more workers can supply the pair. Each payload must run in its own systemd service under `system.slice`. The host needs readable thread membership, cgroup v2 CPU and memory counters, `cgroup.stat.local` with `frozen_usec` and exclusive writable freezer controls for these payloads. Shared daemon work, the outer supervisor and the controller stay outside the pair.

From the checkout root, build the adapter against the same runtime and pinned inputs.

```
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix build --print-out-paths --out-link .lake/cpu-arbitration .#hydra-cpu-arbitration
```

On each participating worker set `managedNix.systemdRun` to the package’s `bin/hydra-cpu-systemd-run` by absolute path. Keep the packaged build helper and Nix executable. The wrapper forwards other commands without registering them. Run the same package’s `bin/hydra-cpu-arbiter 2` as a separately supervised root service on the same host. The argument is the runnable demand threshold for the leader. It sets neither a CPU quota nor Nix parallelism.

Run the wrapper as root and keep `/run/hydra-cpu` private to root. The sampler targets 200 ms between observations. A gap outside 100–500 ms, inconsistent identity or missing required measurement clears the comparison. Exactly two registrations must exist and both must be live. An extra record disables the comparison. Never create or edit the records by hand. Remove stale records only after draining the workers and watchdogs.

For an eligible pair the arbiter can start one transient watchdog even while the policy recommends clearing. The watchdog waits up to 15 seconds after signalling readiness. The arbiter sends only a decision sampled after it observed readiness for the same pair. The message carries the original sample time. A changed or missing pair closes the pipe. The same eligible pair can prompt repeated starts. Readiness alone leaves the registration unspent.

After opening the control file and rechecking both identities, the watchdog requires a sample less than 500 ms old. It spends one nonrenewable opportunity per registration and checks freshness again before acting. Its two-second monotonic timer sets the deadline for requesting thaw. Keep that service alive and independently scheduled with working kernel access. The {bpref "paused-resumption"}[resumption bound] additionally requires a response bound through physical thaw. A failed watchdog or a blocked kernel can leave the build suspended. Retain the charge until whole-attempt quiescence is established. To disable arbitration, stop the arbiter, verify thaw of the original invocations and restore the ordinary runner for future builds.

Only requests reaching the watchdog’s decision checks produce a best-effort `hydra-cpu-watchdog` record to standard error after rejection or cleanup. It includes the invocation, reason, request and release status and sample age. A stale proposal can consume its opportunity if it expires after the registration is marked. A record with `reason=deadline requested=1 release=cleared` confirms that the watchdog read back a cleared freezer request after its deadline. Check physical thaw and renewed CPU progress separately.

# Remote evaluators
%%%
tag := "remote-evaluator-deployment"
%%%

Choose an evaluator and decide where its source and journal will live. For {ref "queue-recovery-deployment"}[guarded recovery], start with {ref "journal-provisioning"}[journal provisioning]. For separate build stores follow {ref "producer-cache-deployment"}[derivation publication] and the {ref "named-authority-deployment"}[worker setup].

## Evaluation worker app

Run `nix run .#hydra-evaluator-worker -- ./evaluator.json` on the evaluation host. The worker listens on `127.0.0.1:50060` by default. An optional IPv4 `HOST:PORT` selects its bind address. The configuration supplies a SQLite `journal` path and `profiles` with `key`, `source`, and `evaluationArgs`. The launcher supplies pinned Iets and SQLite executables. The worker reads the configured source and options for the requested profile. A controller supplies the profile key and attempt identity through the native gRPC start operation and reads committed pages by attempt and ordinal. The current app uses h2c with a trusted controller.

Iets is the default. For direct `nix-eval-jobs`, provision the pinned executable on the evaluator host with `nix build .#nix-eval-jobs --out-link ./pinned-evaluator`. Keep that GC root and obtain the absolute path with `realpath ./pinned-evaluator/bin/nix-eval-jobs`. Set the worker profile's `bindingDescriptor` to `{"nixEvalJobs":"/absolute/path/to/nix-eval-jobs"}`. Set `nixEvalJobs` on the corresponding gateway `remote.profiles` entry to the same path. The launcher still provides Iets. Each direct producer receives `evaluationArgs` followed by `source`. Use arguments supported by that producer and allow instantiation when workers need the resulting derivations. Controlled Iets contexts and branch inventories remain specific to Iets.

The worker records the profile, source, arguments, and evaluator executable with each attempt. The controller checks that binding against its expected profile before accepting the journal view. The operator supplies the stable input and evaluator environment for the judgment being made. An exact replay observes the existing binding without launching another producer. A restarted evaluator can serve its retained pages when it reopens the journal. Replacement of an abandoned producer needs a new authorized attempt.

The `evaluator-start` two-guest VM passed with an independent protobuf client. It exercised fresh and repeated starts, refused changed or unknown profiles, read a genuine Iets report while evaluation was open, and recovered the exact committed page after restarting the evaluator. The evaluator used its configured daemon store. The report service carries discovery observations. Workers obtain the derivations and input closure through their configured store endpoints.

### Supervise a managed evaluation

For {bpref "managed-local-evaluator-join"}[managed local evaluation], provision a private persistent `managedIets.directory` on a Linux systemd host and give the evaluator authority to create transient services. Set a profile's `bindingDescriptor` to `{"managedExecution":"systemd-cgroup-v2"}`. Set `managedExecution: true` on the matching `remote.profiles` entry in the gateway and use either its SQLite evaluator quota in an unused registry or the {ref "named-queue-deployment"}[named queue]. This opt-in applies to single-producer profile mappings. The Linux app supplies the pinned `systemd-run` executable. An explicit absolute `managedIets.systemdRun` can override it.

Keep the configured evaluator executable trusted, its state directory private, and the journal at the same protected absolute path. The managed launcher disables import-from-derivation and uses the local Nix daemon for store operations. The private network and protected cgroup cover the evaluator process tree on that host. Prepare sources before admission or configure {ref "evaluator-input-staging-deployment"}[source staging]. The {bpref "detached-managed-evaluator-capture"}[capture owner] remains active if the evaluator's gRPC process is replaced. Loss of the independent capture owner after begin can leave the attempt open and its hold charged. Remote execution, daemon resource usage, and permanent host loss require their own evidence.

To run `nix-eval-jobs` under the same supervision, keep `managedIets` and the default Iets tool. Use the following worker profile in `profiles`. Replace the example path with the absolute executable path obtained above. Use the same source and arguments in the jobset.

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

Set the corresponding entry in the gateway's `remote.profiles` array as follows.

```
{
  "project": "example", "jobset": "main", "profile": "main-alternate",
  "managedExecution": true, "nixEvalJobs": "/absolute/path/to/nix-eval-jobs"
}
```

The helper supplies `eval-jobs` only for Iets. For either producer it appends `--eval-store daemon --option allow-import-from-derivation false --max-jobs 0` and the source after the configured arguments. Omit `--` and allow instantiation when staging derivations.

Upgrade the gateway, evaluator and detached helpers together before selecting a managed alternate. The private handoff format changed. Let pending commands and captures finish with their original helpers. Preserve the original profile, executable and journal for outstanding starts and retries. Changing from direct to managed admission requires a fresh registry. For scheduled runs, include the new profile in the {ref "named-queue-deployment"}[selection rules] before first use.

### Staging an evaluator source
%%%
tag := "evaluator-input-staging-deployment"
%%%

For a single producer, the evaluator can {bpref "evaluator-input-staging"}[copy a source closure] from a Nix cache before launch. Before installing a staged profile, drain old launches and upgrade every gateway, evaluator listener and detached helper serving that profile. Older Iets listeners can accept the descriptor without staging the input.

Use the same `/nix/store/<hash>-<name>` path in the jobset and the evaluator profile's `source`. Choose a store name containing only ASCII letters, digits and the characters `+-._?=`. Quote the path so the shell treats `?` literally. A subpath, a flake reference or a branch inventory cannot select this mode.

On the trusted origin, set `source` to that path and `store` to the origin store selector. Extract the root's NAR identity before publishing its closure to the cache.

```
nix --store "$store" path-info --recursive --json --json-format 2 -- "$source" |
  jq -e --arg root "${source##*/}" '.info[$root] | select(.) | {narHash, narSize}'
```

Copy this object, with its SHA-256 SRI hash and positive byte count, into both `remote.profiles[].inputArtifact` on the gateway and `profiles[].bindingDescriptor.inputArtifact` on the evaluator. Keep the provider and managed execution fields alongside it. This works with direct or managed Iets and `nix-eval-jobs`. Give a changed source a new profile key and keep the old mapping for outstanding starts.

Add one entry per staged profile to the top-level `inputStaging` array in `evaluator.json`. Supply absolute paths to trusted tools on the evaluator host. Choose a cache whose reference metadata you trust and configure Nix to accept its signatures.

```
"inputStaging": [{
  "profile": "main-alternate",
  "nix": "/run/current-system/sw/bin/nix",
  "nixStore": "/run/current-system/sw/bin/nix-store",
  "cache": "https://inputs.example.org"
}]
```

Staging requires an attributed Start with the expected profile binding and operation token. Only a fresh journal entry starts a transfer. The evaluator checks the cache even if the local daemon already has the input, then verifies the destination closure against that observation. Keep the cache available through staging, retain the daemon's copy through evaluation and supply any inputs outside that closure. A failed copy can leave partial inputs. A recorded staging refusal leaves the producer unlaunched. After repairing the cache, submit a new trigger. An exact retry reads the original attempt without repeating the transfer.

### Provisioning a protected evaluator journal
%%%
tag := "journal-provisioning"
%%%

For guarded recovery, publication repair or managed evaluation telemetry, provision the {bpref "journal-authority-binding"}[journal identity] before admitting work. Choose an absolute `journal` path in a protected directory. The file must not exist. Supply the usual `profiles` in `evaluator.json` and omit `prelaunchAuthority` for this first command.

```
nix run .#hydra-evaluator-worker -- --provision-journal ./evaluator.json
```

The command creates a SQLite journal and prints `hydra-journal-v1:` followed by 64 lowercase hexadecimal digits. Save the entire string as the top-level `prelaunchAuthority` in `evaluator.json`. Use that same string for the evaluator authority in registrations, routes and selection rules. Start the worker normally. On the corresponding `evaluators` entry in `queue.json`, set `authority` to this value and `enablePrelaunch` to `true`.

The {bpref "protected-evaluator-rpcs"}[protected route] checks the journal identity on Start, report pages and report chunks. A failed check or an older peer supplies no fallback to an unqualified call. The protected listener rejects ordinary Start. It also serves legacy reads, which cannot establish journal identity for a recovery decision. For a client that needs ordinary Start, keep a separate unprotected deployment. Both opt-ins default to disabled.

Restrict listener access to trusted controllers. The identity does not authenticate a caller. A client with access to Prelaunch can seal any matching provisioned profile without presenting the scheduler's grant history. Preserve one writable history across address changes. Fence old writers and exclude divergent copies. A backup carries the same identity even when it lacks later decisions.

Provisioning cannot adopt or relabel an existing journal. Inspect any file left by failed provisioning. Route fresh work to a new journal and keep the previous deployment available for outstanding attempts. A protected restart needs the existing file and matching identity. Ordinary mode refuses a provisioned database. Reopening the journal restores observations without restarting a producer that already acquired permission.

### Recording managed evaluation phases
%%%
tag := "managed-evaluation-telemetry"
%%%

On a Linux systemd host with cgroup v2, add `managedIets.telemetry` to sample one managed profile. Omitting it disables sampling. For a new deployment, prepare the local jobset source and create private, writable directories for the journal, managed state and telemetry output. This example uses NixOS paths. Save it as `evaluator.json`.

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

Follow the {ref "journal-provisioning"}[journal provisioning steps] above. Set `prelaunchAuthority` to the returned identity before running `nix run .#hydra-evaluator-worker -- ./evaluator.json`. Use the same protected identity on the controller. An existing protected deployment keeps its original journal and identity.

All telemetry fields are required. Choose a unique managed profile key, the scheduler's worker name and a work key for comparable evaluations. Use absolute paths on the evaluator host. Use local directories supporting hard links for the managed state and recordings. If the recording directory is absent, evaluation can proceed without saving samples. Give the detached service access to the same system manager and cgroup mount. Set `intervalMs` from 1 through 60000 and `intervals` from 1 through 65536.

The {bpref "managed-evaluation-phase-observer"}[observer] runs in the detached capture service for a fresh start. It attaches after the helper reports spawning the evaluator and checks the systemd invocation ID and cgroup path around each reading. It measures elapsed intervals, CPU consumption and sampled charged memory for the command helper and its descendants. The capture service and separate Nix daemon are outside that group. Runnable demand is unavailable. The monitoring settings travel with the detached service and do not change the journal binding. Restarting the public evaluator or replaying Start cannot recover missed samples. A stalled manager query can delay capture service exit. To bound it, point `systemctl` at a trusted wrapper that enforces a timeout.

Look for `<command-nonce>.json` in the telemetry directory. Publication requires at least one complete interval and never overwrites an existing recording. A short execution, late start marker, lost attachment or write failure can leave no file. Inspect the command `unit`, native `profile`, initial delay `offsetUsec` and stop reason `stopped` together. The offset measures time from the helper's timestamp just after spawning the evaluator to the first successful reading. The observer stops at `sampleLimit`, `sourceUnavailable` or `clockStalled`. The capture owner can cancel sampling when journal capture ends. Use the journal and execution authority to check completion and capacity release.

Keep this record intact with its `postSpawn` reference for {ref "aligned-recordings-deployment"}[forecasting from late recordings]. Extracting the profile into a bare array silently moves the first interval to the planning origin. The collector does not update the queue's forecast.

### Publishing derivations from a managed evaluator
%%%
tag := "producer-cache-deployment"
%%%

To stage inputs for a worker with a separate store, add `derivationPublication` at the top level of `evaluator.json` alongside `managedIets`. Omit it to disable publication. This example allows the managed `main` profile to publish the derivation for `ci.job` when it declares `out`. The evaluator reads from its daemon. The worker uses its own local store.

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

Supply an absolute Nix executable path. Create a protected local cache directory and keep the signing key outside the served tree. Set `signer` to the key name. Configure Nix trust on both hosts and serve the directory at the worker's `launchScopes[].derivationCache` URL. A signature name alone cannot authenticate hostile cache metadata.

The managed capture service receives the publication settings at handoff. The journal profile binding omits these settings. Preserve the publication policy, original profile, evaluator store and inputs across delayed starts, replacement and transfer.

The {bpref "producer-derivation-publication"}[publisher] runs after a confirmed report append or exact append replay. Each matching positive report can trigger a signed copy of its derivation closure before discovery finishes. Conflicting reports at different ordinals can both trigger copies. The evaluator checks the selected outputs against the derivation and verifies both closures. A managed worker checks the cache contents. A direct named worker can check the cache advertisement and verify the contents in its own store. It receives no witness of the evaluator's earlier store contents. Publishing inputs grants no permission to build and says nothing about availability of the finished outputs.

The positive `timeoutMs` budget defaults to 30000 and covers the Nix commands for one report. Publication can delay the next report. An error can leave a partial copy. The evaluator logs the failure and continues with the committed report intact. A lost append reply can skip publication. Keep the cache available until workers have staged the inputs.

### Repairing a missed export

Run the {bpref "producer-publication-repair"}[repair command] on the evaluator host with the original {ref "journal-provisioning"}[protected journal], managed profile, executable and input bindings. Keep `managedIets` and `derivationPublication` configured. If `intent.json` contains the retained realization intent's evidence, extract the producer citation with `jq`.

```
jq '.headlessReport | {authority, invocation, attempt, ordinal, binding, name, output, derivation, outputs}' intent.json > citation.json
nix run .#hydra-evaluator-worker -- --repair-publication ./evaluator.json ./citation.json
```

Supply exactly these fields. Preserve the canonical decimal strings for `invocation`, `attempt` and the zero-based `ordinal`. Keep `binding` as lowercase hexadecimal including the 32-byte operation token, `name` as literal components and `outputs` as the complete ordered list of name and path pairs, including any `null` paths. The scheduler's operation, assignment and store selector stay outside the citation.

The command reads the cited positive report from an open or sealed journal and checks the configured selection against the unique matching managed profile. It attempts one export under the current cache policy and verifies the closure even on a warm cache. Retry the same citation after an error or lost reply. A lost origin or damaged cache can require separate restoration. A successful check describes that transfer only. It creates no grant, launches no producer and provides no guarantee of later availability.

To retry on every evaluator startup, add `"repairPublicationOnStartup": true` at the top level of `evaluator.json`. This requires a provisioned `prelaunchAuthority` and the managed publication configuration above. The {bpref "producer-publication-sweep"}[background pass] applies the current export policy to matching committed reports, including previously published ones. It can publish even if the listener fails to bind. Keep the original profile, executable and store mapping stable and permit only appends to the report history. Do not run `VACUUM` during the scan.

Each startup scans through the initial maximum report row identifier. A failed export leaves later reports eligible. An inventory error stops the pass. Interrupted scans, failed exports and later appends can require an explicit repair or another startup. Repeating Start alone does not launch a scan.

## Trigger registry listener

Run `nix run .#hydra-trigger-registry -- ./registry.json 127.0.0.1:50080` to serve the {bpref "native-trigger-registry"}[jobset trigger registry] over native gRPC. A standalone listener accepts an IPv4 address or bracketed IPv6 address such as `[::1]:50080`. The JSON configuration supplies a stable `authority` name. Use `"backend": "sqlite"` with an absolute `database` path for colocated processes, or `"backend": "postgres"` with a `postgres` object containing `service` and an absolute `serviceFile` for one fixed writer. The app supplies the pinned database clients. Its listener uses h2c with trusted clients.

Several listener processes or hosts can use the same logical authority when they reach the same durable registry. Clients can change listeners without changing their authority, scope, or trigger identity. The standalone Lean client accepts a DNS name or a numeric address. Resolution, connection and RPC share a deadline. Only a failed connection permits trying the next resolved address. After an uncertain reply, retry the same operation against the original history. Use a shared PostgreSQL writer for standalone listeners on separate hosts. Protect any change of writer with its own fence and committed-history evidence.

For {bpref "web-native-trigger-registration"}[gateway trigger registration over gRPC], set `"colocatedGateway": true` on the SQLite listener configurations and give them the same `authority` and protected SQLite file. Bind each listener to `127.0.0.1` on a distinct port. Add `remote.triggerRegistry` to the web configuration with the same `authority` and its list of listeners.

```
"triggerRegistry": {
  "authority": "production-web-triggers",
  "listeners": [{"port": 50080}, {"port": 50081}]
}
```

For these local listeners, `host` defaults to `127.0.0.1` and `localhost` selects the same address. Each accepts a positive `timeoutMs`, default 1000. The gateway can retry the exact operation at another attached listener. Keep `remote.registry` on the same protected SQLite file. All processes share one local filesystem namespace and one writable history. Preserve its committed prefix when recovering the file. The gateway refuses this option with a PostgreSQL registry and refuses a listener serving a different SQLite file. With no reachable attached listener, trigger requests and recovery reads stay unavailable. A separate trigger persistence service remains a {bpref "separate-trigger-registry-authority"}[deployment obligation].

### Assigning invocation ranges

Independent standalone SQLite or PostgreSQL registries sharing a journal can use {bpref "registry-invocation-ranges"}[disjoint ranges]. Before registering any runs, give every owner the same `invocationRanges` array in `registry.json`. Each registry's top-level `authority` selects its own interval. These names identify registry owners, independently of the evaluator journal identity.

```
"invocationRanges": [
  {"authority":"registry-a","first":1,"last":1000000},
  {"authority":"registry-b","first":1000001,"last":2000000}
]
```

Give each owner a unique nonblank name of at most 1024 UTF-8 bytes. Supply nonoverlapping inclusive bounds from 1 through 9223372036854775807 as JSON integers. The registry binds the complete assignment on first use. Reordering entries preserves it. Omitting it or changing even another owner's interval then fails. Exhaustion blocks fresh allocations while existing triggers still support exact replay and conflict checks.

Before enabling ranges, stop all older registry listeners, readers and writers. A legacy listener can return another owner's receipt even when the database blocks new allocations. Set `backend` explicitly and omit unused settings. The listener rejects unknown top-level fields and a null `invocationRanges`.

Keep each owner's durable registry exclusive and intact. Operators must coordinate the same allocation across installations. The listeners cannot detect an independent conflicting manifest or a fork of one owner's history. There is no live repartitioning. Omit `invocationRanges` for ordinary allocation or when using `colocatedGateway`.

## Connecting the web gateway

For a single evaluator or a fixed web shard, a retained authority beginning with `hydra-journal-v1:` selects the {ref "journal-provisioning"}[protected route]. A malformed identity with this prefix prevents attachment. The direct and pooled gateways use the identity for Start and reads. In scheduled mode the gateway observes the original attempt and the scheduler issues Start. The gateway never invokes Prelaunch.

The optional `remote` web configuration chooses an evaluator `authority`, IPv4 `host`, and `port`, with a profile mapping for each configured jobset. The evaluator profile's source, arguments, and executable agree with the expected binding. The authority names the durable attempt and journal namespace. Preserve that identity and the journal when moving the endpoint. A SQLite or PostgreSQL `registry` supplies the gateway's trigger, registration, and completion records. The configured evaluator endpoint and the `tools.store` origin for derivation transfers serve separate roles.

Use one shared trigger registry for gateways that reach the same evaluator journal. Separate registries need disjoint invocation ranges, as in the Kubernetes fixture, or separate journal histories. A collision with a different binding leaves the affected evaluation pending. An identical binding looks like an exact replay. See {bpref "durable-journal-invocation-allocation"}[invocation allocation].

An exact trigger retry keeps the original profile, executable and operation. A single placement also fixes the journal at registration. With {ref "evaluation-alternatives"}[scheduled alternatives] the trigger preserves a roster and the grant fixes the journal. To change providers on one journal, add a new worker profile key and update the gateway mapping for fresh triggers. Keep the old profile available until every accepted start has completed. To change journals, move the old endpoint into `remote.retainedEvaluators`, for example `[{"authority":"old","host":"127.0.0.1","port":50060}]`, and set `remote.evaluator` to the new authority and endpoint. Configure each authority once. With `remote.evaluationAdmission`, include both authorities before opening the pool and exchange their active and retained roles on restart. Preserve the original journal and input bindings for all outstanding runs.

In {ref "named-queue-deployment"}[scheduled mode] the scheduler checks the remote journal binding, registers selected outputs and recovers grants. On the direct store route, the gateway registers selections and dispatches only on a fresh guarded assignment. A recovered direct call without a terminal decision stays pending. A persisted terminal verdict can outlive the gateway's in-memory output details. Recovering the path and publication evidence requires a retained observation.

### Share evaluator slots and worker reservations

To share a limit on evaluator producers, set `remote.evaluationAdmission` to `{"pool":"evaluation","slots":2}` when first opening a jobset registry. All gateways for this pool use the same protected database, roster of journal authority names, pool name, and quota. With SQLite the quota can cover the active and retained evaluator authorities and fixed shard workers in the same registry. With PostgreSQL use an explicit registry service or the routed native worker configuration. The PostgreSQL gateway binds the evaluation policy and completion policy together before it serves requests. Its evaluation pool has a separate quota from native realizations.

The gateway retries registered evaluations waiting for capacity. It releases a slot on a verified journal terminal showing the producer never launched, the successful exit of a directly configured producer, or the exact managed cgroup receipt on an opted-in route. A refused Start call alone cannot release a slot. An observation without the required execution evidence leaves the hold charged. See {bpref "shared-gateway-evaluation"}[shared gateway evaluation].

For multiple gateway processes on one host, set `remote.reservations` to an object such as `{"pool":"realization","slots":2}` on an unused SQLite registry. Configure every gateway to open the same protected local database with the same pool name and quota. The quota must fit every configured worker's call limit because the shared pool applies to all workers together. The pool releases a slot after a checked synchronous realization response or a pre-dispatch rejection. An unavailable worker response leaves the issued call pending and its slot charged. See {bpref "shared-gateway-realization"}[shared gateway realization].

The direct shared mode persists the {bpref "shared-gateway-historical-realizations"}[winning worker and selected path] with the success decision. A replacement can display that path from the original receipt. Current availability requires a store observation or the retained publication mode below.

### Publish results and protect the registry

Set `remote.publication` on an unused SQLite registry to require a retained closure at a colocated Nix destination. Set `store` to an explicit local Nix store, such as `local` or `local?root=/var/lib/hydra/artifact-store`. The gateway account needs permission to import into that store and register indirect GC roots. The destination must accept the closure under its own trust configuration. Supply an absolute, persistent, protected `rootDirectory` outside Nix's recursively scanned root directories. Give each completion registry that shares the directory a distinct `authority` number. The `destination` label identifies the store to site readers.

```
"publication": {
  "destination": "web-artifacts",
  "store": "local",
  "rootDirectory": "/var/lib/hydra/artifact-roots",
  "authority": 1
}
```

Every gateway opening this database uses the same destination binding and completion policy. Supply `remote.reservations` and `remote.publication` together on an unused SQLite registry to require both the shared quota and retained publication. A lost realization reply before publication preparation leaves the work pending and the slot charged. Recovery can resume an exact retained preparation without repeating the realization request.

The site labels the completed build as a recorded success and displays the current retention verification at the named destination. The output path belongs to that destination when verification succeeds. The realization worker column names the producer when that label is available. When the gateway returns an unconfirmed retention observation, the site keeps recorded success and withholds the output path.

Keep the registry and root directory across gateway restarts. The gateway registers the roots and has no release operation. Automated reclamation and database promotion need separate deployment coordination. See {bpref "gateway-retained-publication"}[retained gateway publication].

The `remote-jobset-gateway` VM exercised the browser form, evaluator, and realization store on three guests. It checked that a named output and its dependency were usable at the worker before evaluation closed. After replacing the gateway, it replayed the browser trigger, verified the same run identity, and observed one evaluator launch.

## Splitting one evaluation across hosts

The {bpref "remote-evaluation-chunks"}[Lean shard driver] accepts a fixed set of Iets chunk assignments. Use the same immutable logical Nix store path and compatible pinned tooling at every evaluator. A worker needs the input closure available at that path. Each assignment names the evaluator authority, origin store, profile, and child attempt. Construct the profile using `ParallelEvaluation.profileFor` so worker configuration and the controller's expected binding agree on the parent, snapshot, context, and geometry. The controller uses the existing native Start and page calls at each endpoint.

The driver forces pure evaluation and disables IFD for this path. It restricts invocation options, including aggregate rewriting. A profile binding records the declared context. The deployment establishes that the staged source, evaluation environment, and origin store have that meaning. Callback work can proceed on an attributed report while other shard readers run. Callback replay preserves the report's citation. The recipient must make its effects replay-safe. A completed read accounts for journal positions within that attempt. It supplies no additional name coverage.

For a fixed sharded web jobset, set `remote.shards` to an array of policies with `project`, `jobset`, and `plan`. The plan supplies `snapshot`, `context`, an absolute `iets` executable path, numeric `depth` and `parallelism`, and a `workers` array in chunk order. Each worker supplies `authority`, `host`, `port`, `originStore`, and `profile`. Use one SQLite trigger registry for the cooperating gateways. An all-sharded configuration can omit `remote.evaluator` and `remote.profiles`. Ordinary jobsets can still use that separate evaluator. To quota the actual producer processes across gateways, enable `remote.evaluationAdmission`. The `parallelism` setting bounds reader tasks per traversal. Each shard slot is released independently of other children and parent closure. See {bpref "shared-shard-evaluator-admission"}[shard admission].

Set `remote.shardReplayReports` to configure the number of rows the gateway can replay per settled child during closure. For ordinary capture a positive budget applies to each verification pass, with a default of 100,000 rows. Progress resumes from the retained ordinal on the next reconciliation or after a restart. A zero budget leaves any nonempty ordinary journal pending. Mixed capture keeps a whole-journal budget bounded by its retained inventory limit. Pending details show checked progress or the row count that exceeded the bound. This gateway setting can change across restarts while the retained run and producer journals preserve their identities. See {bpref "iets-shard-replay-budget"}[replay bounds].

Provision each worker's profile for the same source and user options as the jobset. Append `--pure-eval`, `--option allow-import-from-derivation false`, and `--max-jobs 0`, followed by `--chunks COUNT`, `--chunk INDEX`, and `--chunk-depth DEPTH`. For this static form, its `bindingDescriptor` uses `version` 2, the UTF-8 byte arrays of `snapshot` and `context`, and `authority`, `originStore`, `chunk`, `count`, and `depth`. The configured profile stays fixed across trigger IDs. The gateway binds each fresh trigger's operation to each child's journal in the Start exchange. Keep the original journal namespaces, source, effective context, and artifact origins available to recover previously accepted runs.

To move a listener serving an existing run, reopen its original durable journal at the new address, update its `host` and `port` under the active `remote.shards` plan, and restart the gateway. Keep `authority`, `originStore`, and `profile` unchanged. The gateway requires the new listener to show the original attempt and binding before resuming that journal. A new address serving an empty journal leaves this run pending. The `parallelism` setting comes from the active configuration and can change across gateway restarts. Keep the original admission route attached to its original journal while it can still receive Start. See {bpref "web-shard-listener-reattachment"}[listener reattachment].

### Mixed report and inventory rows

For {bpref "web-mixed-shard-orchestration"}[mixed capture], run `nix build --no-link --print-out-paths .#iets-with-branch-inventory` on Linux. Set the evaluator's top-level `iets` and the gateway shard plan's `iets` to the same absolute `bin/iets` path from that package. The evaluator app uses this configured executable when supplied.

Set the plan's `inventoryRowLimit` to a positive count per producer. Keep the worker's version 2 `bindingDescriptor` and add `"branchInventory": {"version": 1, "rowLimit": N}` with that same count. Use the same snapshot, context, authority, origin, and chunk fields. In this mode, stop the profile arguments after `--max-jobs 0`. The direct launcher supplies `--emit-branch-inventory` and the chunk options from the binding. The row limit counts inventories, reports, and diagnostics in one sequence. Mixed capture requires a direct evaluator profile.

The gateway checks the retained inventories for contradictions when sealing the finite request. The configured job names still require positive evidence. An unreported name remains unknown. A row cap breach can leave a readable prefix without a terminal marker.

The site can display a selected realization while any shard remains open. Its successful parent seal concerns the finite configured job names, and each accepted build stages from the cited producer store. The controller retains a partial failure or certified unsatisfied request when supported by checked evidence. An unavailable journal remains pending. The fixed plan supplies the producer placements. Capacity for delegated evaluation and changing those placements safely are separate deployment concerns. See {bpref "web-shard-orchestration"}[static sharded jobsets] and {ref "distribution-study"}[alternative discovery backends].

## Remote discovery correspondence

An agent can run the existing `iets` CLI beside its Nix daemon using a fixed effective input observation and evaluator context. Each accepted report must remain attributable to its invocation. If a replacement starts evaluation anew, give its result a distinct identity or establish that its reports extend the accepted prefix as one admissible discovery. Equal input keys can admit several incompatible discoveries. An eligible accepted report can support dispatch during evaluation. The worker may stage the derivation closure after assignment and establish its usability when consuming it.

The {bpref "single-job-controller"}[one-shot Lean controller] coordinates one evaluator and a local work task. A deployment that resumes discovery across process replacement needs durable invocation and report observations under the delivery contract.

The receiver can close a discovery once it has accounted for the occurrences promised by the delivery interface. An adapter for reordered delivery can identify occurrences by invocation and ordinal and close after accounting for the declared final range. If the adapter acknowledges a resumable cursor, its committed prefix must survive the covered failures at that cursor. A terminal message can arrive while the only valid report for job `b` is still in transit. The receiver must keep `b` unknown at that point and accept the report when it arrives under the same authority. A coverage certificate then specifies the scope in which a missing report establishes absence. Process exit and delivery accounting establish separate facts.

:::theorem "remote-discovery-refinement" (parent := "deployment-refinement") (uses := "accepted-report-prefix, job-membership, reference-closure, report-delivery-refinement") (tags := "open-obligation")
*Open obligation.* Relate an execution with reordered, replayed, or interrupted report delivery to the accepted prefix for the assigned observation. Repeated delivery of one occurrence leaves its accepted answer unchanged. Reports that have lost authority for that invocation leave the accepted view unchanged. Show that the delivery evidence suffices to apply the abstract close with any independently justified coverage, and that dispatch of a known job can use the prefix while it remains open. Establish derivation closure usability at the store where the worker consumes it.
:::

:::proof "remote-discovery-refinement" (uses := "accepted-report-preservation")
Use the checked receiver projection after relating runtime deliveries and retained cursors to its steps. The deployment must justify source attribution, stable report identities, and any coverage certificate. For the `iets` adapter the proof also requires {bpref "iets-derivation-correspondence"}[derivation correspondence].
:::

# Placement and scheduling inputs
%%%
tag := "placement-inputs-deployment"
%%%

Start with the {ref "reconciliation-deployment"}[queue configuration]. The inline planner needs no listener. To run a separate planner, choose the {ref "remote-placement-deployment"}[reference service] or {ref "highs-placement-deployment"}[HiGHS]. For a supervised local example see {ref "local-planner-deployment"}[the launcher settings].

To tune placement, compare the {ref "placement-evidence-deployment"}[available inputs] and inspect {ref "scheduler-reports-deployment"}[the decision and grant reports]. For live input estimates, first configure {ref "queue-eligibility-deployment"}[worker eligibility] and then {ref "worker-locality-deployment"}[the store probes].

## External placement and restarts
%%%
tag := "remote-placement-deployment"
%%%

For {bpref "remote-queue-placement"}[external placement], add `"remotePlanner": {"host":"127.0.0.1","port":50080,"timeoutMs":10000}` to `queue.json`. Use `forecast`, `recordingForecast`, `localityForecast` or `workerLocality` for the optional comparison. Run `nix run .#hydra-scheduler -- 127.0.0.1:50080` to serve the reference planner, or provide a service implementing `lean/Hydra/Scheduler/Grpc/scheduler.proto`. Use a numeric IPv4 address or `localhost` on a trusted network. The remote planner calls in one planning sweep share a deadline. The budget defaults to 10,000 milliseconds and supports 1 through 60,000 milliseconds. Registry reads and grant transactions have their own timing.

If the first remote call fails, fresh offers wait and `--once` exits with a failure. A continuing queue checks durable receipts and retries planning on subsequent wakes. If only the forecast comparison fails, the queue keeps the first validated plan. The comparison uses requests from the same window and the remaining time budget without advancing the scan again. Allow room within `plannerWindowBytes` for the additional resource dimensions and charges. An oversized comparison leaves the original plan available. The RPC deadline does not bound local forecast file reads.

The scheduler's {bpref "scheduler-payload-envelopes"}[application payload limits] default to 256 KiB on each endpoint. Use `--request-bytes N` and `--reply-bytes N` on the server. Use optional `requestBytes` and `replyBytes` in `remotePlanner` for the client. Each accepts a positive byte count up to 4,194,304. A client's larger request can reach and be refused by a smaller server. A smaller client reply limit can refuse a reply the server permitted. The queue discards the refused exchange. A refused comparison leaves the first validated plan available.

The external route sends a {bpref "remote-planning-windows"}[window] of whole ready requests. Independently tune it with the top-level `plannerWindowBytes` field up to the client request limit. Its default is the smaller of 256 KiB and that request limit. Individually oversized requests are reported and stay waiting. Keep the ledger and the configured set of evaluation scopes to resume the {bpref "durable-window-cursor"}[scan] across repeated `--once` invocations. A valid empty plan advances the cursor. Later wraps reconsider still-ready requests when a process exits after recording consideration and before granting work.

### Upload a snapshot from a separate client

To enable {bpref "native-placement-upload"}[positional snapshot upload] on the reference service, run `nix run .#hydra-scheduler -- 127.0.0.1:50080 --upload-bytes 33554432`. Use `Hydra.Scheduler.Grpc.Upload.planBefore` from Lean or the messages in `scheduler_upload.proto`. The server supports the existing `Plan` RPC at the same address. The headless queue still uses independently planned windows, which can lead to different placements from one complete snapshot.

The upload uses the request and reply limits for each RPC. Its header, each complete request, and each individual selection must fit the corresponding message envelope. The server retains at most eight uploads in memory by default and checks the explicit byte limit per upload against the accumulated serialized input and the stored result entries. A solver materializes the complete observation after close. Route every call for a handle to the same server process. Idle input or output can expire after one minute and callers can release it earlier. A process restart loses the session. Calls that may have lost a Begin reply can start a fresh upload, while a retained handle supports exact append and finish replay.

## HiGHS placement service
%%%
tag := "highs-placement-deployment"
%%%

Run `nix run .#hydra-scheduler-highs -- 127.0.0.1:50080` and configure that address as the queue's `remotePlanner`. The service uses the pinned HiGHS executable and the same scheduler protobuf protocol. It seeks to place the most ready requests whose offered charges fit the supplied snapshot. Set `--time-limit-ms` to change the default 1,000 ms solve budget. The process has one solver thread and a one-second allowance to write its result before an outer timeout sends a termination signal. Set the caller's deadline with room for transport and this process budget.

The `--request-bytes` and `--reply-bytes` flags set the planner's application envelope independently of the solve budget. Use matching limits on the calling queue.

The {bpref "highs-snapshot-advice"}[adapter] records the correlated snapshot, termination reason, and checked selection count in its service log. A time limit can either supply checked advice or report the absence of an incumbent. The queue owns reservation and dispatch.

## Choosing scheduling inputs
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

### Use a prepared forecast file
%%%
tag := "prepared-forecast-deployment"
%%%

The optional `forecast` file supplies `resources` with `name`, `limit`, and predicted `held` values. Each row in `offers` associates a `request` in `request/generation` format and an `alternative` with a `charges` vector in resource order. Include the destination `machine` and the work `kind` on every row. The queue checks the machine when supplied. An omitted kind now defaults to `realization`. Update hand-written evaluation rows to include `"kind":"evaluation"` before upgrading the queue. An explicit `null` or unknown kind makes the file unusable.

Supply estimates for every alternative of every selected request. The second call uses the same planner with the forecast dimensions added. A proposal that changes the selected requests or their order leaves the first plan in effect.

Upgrade both scheduler and generator before relying on these optional top-level forecast fields.

* `snapshotId` must exactly match the parent snapshot used for hard placement. Supply the nonblank identifier without the RPC window or forecast suffix. The planning event records it as `snapshot`. Identifiers can repeat across processes and restarts.
* `validUntilMs` requires an earlier `originMs`. Supply both as nonnegative integer Unix milliseconds. The queue checks its wall clock before the comparison call and after the reply. Both readings must be at or after `originMs` and strictly before `validUntilMs`. Keep the producer and scheduler clocks synchronized.

Failed checks, including clock errors for timed forecasts, keep the first plan and yield `phaseAdvice` of `unavailable` when reported. Omit unused fields instead of supplying `null`. An origin alone sets no expiry. Operators must keep reusable forecasts current and scoped to the intended queue.

## Forecasts from evaluation and realization phases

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

## Align a late recording with a proposed start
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

## Compare placements with current worker load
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

## Collect a Linux realization profile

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

## Choosing a worker by missing input bytes
%%%
tag := "worker-locality-deployment"
%%%

For the {bpref "queue-worker-locality"}[live comparison], provision at least two eligible placements of the same realization. For example, add claimant `"20"` at `127.0.0.1:50071` beside `"19"` at `127.0.0.1:50070` in both `realizationWorkers` and `realizationEligibility.workers`. Give the selection in `materialization` a second placement with a distinct ID, worker and operation. Match each placement’s profile to its launch scope key, for example `"build"` on both workers.

For direct workers without a cache, use a complete signed origin such as `local?root=/srv/hydra/origin` and separate targets such as `local?root=/srv/hydra/a` and `local?root=/srv/hydra/b`. Update the store selectors in the selection, placements and matching launch scopes before registration. Without a separate metadata source, using the same local store for origin and target gives zero on every successful observation of a stable store. Replicate the evaluator’s derivation closure to each origin. A missing source path makes the estimate unavailable even if the scheduler can read the derivation from its separate `metadataStore`. These sources must agree on the derivation.

Set `footprintScope` at the top level of each worker configuration and on its entry in `realizationEligibility.workers`. For example, use `"store-a-1"` on claimant `"19"` and `"store-b-1"` on claimant `"20"`. Use at most 256 UTF-8 bytes without NUL and include a character other than space, tab, carriage return or line feed. Rotate the identifier on store replacement or restore. This identifies the target store separately from the ledger’s `scope`. Protect the channel and route probes and execution to the same worker. A matching label or digest cannot authenticate a peer.

Use a named worker with an explicit claimant and dynamic `launchScopes` in `/nix/store`. All scopes on that worker must use one target. A direct `namedAuthority` worker without a cache may compare separate local origins and targets. Managed workers still use `local`. A direct `namedAuthority` worker with `derivationCache` uses identical origin and target selectors. It can select `local`, `local?root=/absolute/path`, `daemon` or `daemon?real=/absolute/path`. Daemon advice requires a provisioned direct cache in every scope. Use an absolute cache URL with no query, fragment, embedded NUL or whitespace. Static profiles supply no estimates. Omit `footprintScope` to leave both methods unregistered.

### Choose how to count shared paths

Add `"workerLocality":{"maxOffers":8,"timeoutMs":5000}` beside `realizationEligibility` on the named queue. Use 1 to 256 offers and 1 to 60000 milliseconds. The default `perOffer` comparison adds missing bytes for each job separately. A shared input can count twice at one destination. Omit `workerLocality` to disable probing. Missing pins, another comparison, unexpected keys inside `workerLocality` or an invalid accounting mode are configuration errors.

For workloads with shared inputs, upgrade every queue scheduler before enabling `perStore`. Older schedulers can silently ignore `accounting`. Use a distinct `footprintScope` per claimant, each naming a different receiving store. The queue rejects duplicate pins. Two different labels can still alias one physical store. Replace the entire field with `"workerLocality":{"maxOffers":8,"timeoutMs":5000,"accounting":"perStore"}` after checking the routes.

The queue starts each live comparison with single-offer `Observe` calls. The same `footprintScope` pin enables {bpref "worker-footprint-group"}[`ObserveGroup`] on a compatible worker.

Send one canonical `GroupRequest` of at most 32 KiB with 2 to 256 proposals in `batch.members`. Use one claimant, store scope and fresh 32-byte challenge throughout. Each `(request, generation)` pair must be distinct. Different proposals may name the same derivation. All must resolve to one launch profile before metadata reads begin. The reply carries one count and the digest of the ordered request. If a required group exceeds either limit, the scheduler keeps its first placement. The limits apply only to the comparison. Reusing the same request can admit an old zero. Restrict access since comparing counts can reveal shared inputs.

### Check the proposed move and the grant

Run `nix run .#hydra-scheduler -- reconcile ./queue.json`. After the first validated placement the scheduler probes the eligible alternatives for the selected requests. The queue skips comparison if that selection includes an evaluation, there is no choice, the alternatives exceed `maxOffers` in total or a hard resource already uses the name `transferBytes`. An unknown estimate for any required offer leaves the first plan in place. Independently, failed eligibility checks can withhold a placement or cause replanning.

With `perStore`, only a proposed change that strictly lowers the per-offer sum triggers the {bpref "worker-locality-grouped"}[additional check]. It compares both plans at the destinations whose groups changed. A singleton reuses its score. Two or more jobs need a group reading, even for identical derivations. Keep one launch profile per destination across both plans. Older workers can serve single offers. If a required group call fails or the combined sum does not strictly decrease, the queue keeps the first placement.

The {bpref "worker-locality-grouped-cost"}[whole-plan decrease] requires accurate totals from distinct, stable stores. A saving for the full proposal need not hold for the subset that wins grants. Registrations can also change before launch.

The shared monotonic deadline includes the single offers, second plan and any group probes. Prior eligibility checks are separate. A worker route’s `timeoutMs` can shorten its call and defaults to 5000. Each query shares one two-second budget across up to 256 distinct paths in at most 16 source batches including all roots and one local batch, with at most 1 MiB of JSON per command. These bounds govern acceptance. Cleanup can take longer.

Configure `reportAuthority` to check `phaseAdvice` in the {bpref "scheduler-admission-reporting"}[planning report], then inspect the independent grant receipts. The `execute-realizations` consumer follows the committed assignment. Staging and verification remain the worker’s responsibility. Test {ref "worker-locality-checks"}[input reuse] and measure {ref "warm-transfer-checks"}[cache responses] separately. Extra metadata can outweigh an avoided archive.

# Kubernetes and Helm
%%%
tag := "helm-overview-deployment"
%%%

Use the web and backend releases together for browser jobsets with managed builders. Use the worker release separately for the {ref "warm-worker-deployment"}[direct worker pool]. The queue and authority services for that pool run outside the chart.

## Example setups with the Hydra Helm chart
%%%
tag := "kubernetes-helm-deployment"
%%%

The chart in `deploy/helm/hydra` supplies three example values files. All roles default to disabled. To inspect the four tested manifests without a cluster, run the following from the repository root.

```
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
examples=$(nix build --no-link --print-out-paths .#hydra-helm-examples)
ls "$examples"
```

The output contains rendered Kubernetes resources. Compare `web.yaml` with `web-concurrent.yaml` to see how the replica counts and routing change. To try your own values, render the corresponding release with Helm.

```
chart=deploy/helm/hydra
helm template hydra-backend "$chart" -n hydra -f "$chart/examples/backend.yaml"
helm template hydra-web "$chart" -n hydra -f "$chart/examples/web.yaml"
helm template hydra-web "$chart" -n hydra -f "$chart/examples/web.yaml" --set web.concurrent=true
helm template hydra-workers "$chart" -n hydra -f "$chart/examples/workers.yaml"
```

Replace placeholder images, node names, addresses, profiles and authority pins before installing. See `deploy/helm/hydra/README.md` for backend and web installation commands.

## Configure the backend and web releases

* *Fixed backend* (`examples/backend.yaml`) — The evaluator Deployment requests one Pod on a named host with a local journal, Nix store and daemon socket. Run the {bpref "kubernetes-managed-builder-endpoints"}[managed builders] under systemd on their hosts. Each `builders` entry creates a Service and EndpointSlice for a configured IPv4 address. Probe each worker separately because its endpoint declares readiness even when the process is down.
* *Web gateways* (`examples/web.yaml`) — In the `hydra` namespace, install `hydra-backend` first and supply its assigned Service addresses to `hydra-web`. Provide Envoy Gateway, its listener, the CloudNativePG cluster, writer Service and application Secret separately. Each jobset has a hostname, HTTPRoute and Service. The Perl UI and Lean gateway run together. Separate registries sharing an evaluator journal need disjoint invocation ranges. The primary serves alone by default. The test driver starts the replacement and switches Service selectors. Set `web.concurrent=true` to serve both frontends on separate hosts.

Neither web mode autoscales. Adding a frontend leaves worker capacity unchanged. One desired evaluator replica cannot exclude a second producer during an update. The tests retain the original journal disk. A surviving PostgreSQL trigger alone cannot recover lost reports. See {bpref "replicated-jobset-service"}[continued service after host loss] for the open obligations.

## Configure a worker release

* *Reusable workers* (`examples/workers.yaml`) — Each `workers` entry creates a ConfigMap, Deployment and Service for a direct worker using the host Nix daemon. The example starts A with one Pod and B at zero. Follow the {ref "warm-worker-deployment"}[installation walkthrough] to configure the separate named queue, {ref "named-authority-deployment"}[authority listeners] and {bpref "kubernetes-warm-worker-scaling"}[scaler] on one protected SQLite ledger. The walkthrough disables the example’s `trustDirectSuccess` setting on both workers. Enable it only if success proves that all work charged to the attempt has stopped, including descendants.

For external CI, choose a {ref "headless-admission-deployment"}[headless build entry point] before installing workers.

## Verify the deployed behavior

The K3s tests use their own values. See `nixos-tests/kubernetes-hydra.nix` for the {ref "kubernetes-failure-checks"}[browser and failure scenarios] and `nixos-tests/kubernetes-warm-pool.nix` for {ref "warm-worker-checks"}[worker scaling] and {ref "warm-jobset-checks"}[jobset submission with worker Pods].

To check the optional worker features, follow {ref "warm-pressure-checks"}[the pressure experiment] and {ref "warm-transfer-checks"}[the input transfer checks]. For failure assumptions see {ref "replicated-controllers-deployment"}[replicated controllers].

# Autoscaling direct realization workers
%%%
tag := "warm-worker-deployment"
%%%

Each {bpref "warm-pool-controller"}[warm pool] claimant has one Deployment and stable Service. A committed grant can wake a cold worker. A pending request without a grant cannot. An optional {ref "warm-pressure-deployment"}[pressure rule] can prepare a standby before its first grant. Readiness and available capacity are separate observations.

For a new pool, prepare the image and queue before installing the {ref "kubernetes-helm-deployment"}[worker chart]. For an existing pool, use {ref "warm-worker-inspection"}[inspection] to check the current bindings. See {ref "worker-loss-deployment"}[worker loss] or {ref "replace-scaler-deployment"}[scaler replacement] before changing a live deployment.

The scaler requests zero or one replica per configured claimant. The optional {ref "highs-placement-deployment"}[HiGHS planner] proposes placements. The queue checks and charges its own resource limits. Neither step sets Pod resource limits or changes the host Nix daemon’s settings.

On each host, configure `max-jobs` for concurrent local builds and `cores` for the parallelism hint passed to each builder as `NIX_BUILD_CORES`. Pod limits do not constrain work delegated to the host daemon. The separate {ref "cpu-arbitration-deployment"}[freeze and thaw controls] require isolated managed builds and exclude these daemon builds.

Reserve distinct claimant numbers on the ledger for each worker and for unrelated evaluators. Check retained grants before reusing a number. The scaler sees every held assignment for that claimant. An evaluator grant can wake a builder with the same number even when it uses none of the builder’s slots. Different resource names do not isolate those charges.

## Prepare the worker image

Use x86-64 Linux, an existing private cluster, Bash, Nix with flakes, GNU tar, jq, Helm and kubectl. The ledger host must reach the Service IPs. The Pods must reach its {ref "named-authority-deployment"}[protected listeners]. Replace `192.0.2.2` and the node labels `kube1` and `kube3` throughout. Use trusted nodes and images. A worker with daemon socket access can request host builds.

From the checkout, read the generated tag from the image archive. Keep the shell variables for the Helm step and stop on any error.

```
set -euo pipefail
umask 077
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
archive=$(nix build --no-link --print-out-paths .#hydra-realization-worker-image)
source_image=$(tar -xOzf "$archive" manifest.json | jq -er '.[0].RepoTags[0]')
tag=${source_image##*:}
image=docker.io/library/hydra-realization-worker:$tag
pull=Never
```

For offline K3s, transfer the archive to each selected node as `worker.tar.gz`. On each node run the following and check the exact image name and tag.

```
sudo k3s ctr images import worker.tar.gz
sudo k3s ctr images list --quiet
```

For a registry instead, authenticate Docker and provision pull access on both nodes. Replace the example repository and use immutable tags.

```
image=registry.example.org/ci/hydra-realization-worker:$tag
pull=IfNotPresent
docker image load --input "$archive"
docker image tag "$source_image" "$image"
docker image push "$image"
```

The image supplies `/bin/hydra-realization-worker`, `/bin/nix` and `/bin/nix-store`. The chart mounts the daemon socket directory at `/nix/var/nix/daemon-socket` and the host store read-only at `/host/nix/store`. The image keeps its runtime at `/nix/store`. Both worker selectors use `daemon?real=/host/nix/store` with logical `storeDir` set to `/nix/store`. Prepare each eligible daemon with the exact derivation closure or configure the cache below. Matching selector strings on separate hosts do not transfer job inputs.

## Prepare the queue and listeners

Start with the single-selection `queue.json` from the {ref "named-queue-deployment"}[scheduled queue] example before initialization. Use fresh registry and ledger paths with no pending work, one writable history and current launch writers. Initially omit `realizationEligibility` and `workerLocality`. The optional comparison below adds them after installation. Configure both daemon placements. This example adds one slot per worker to the shared `jobs` budget. Copy the resulting `resourceLimits` to the gateway's `remote.namedQueue` before starting it.

The inherited `jobs` maximum of two can be exhausted by one evaluation and one build. To run two builds while an evaluation is active, use a maximum of at least three before initialization. Allow four for two evaluations and both builds. Match this limit across gateway, authorities and scheduler. The separate slot limits still permit only one build per worker.

```
jq --arg store 'daemon?real=/host/nix/store' '
  .resourceLimits += [{name:"slot-a",maximum:1},{name:"slot-b",maximum:1}] |
  .materialization.selections[0] |= (
    .originStore = $store |
    .placements = [
      {id:"a",worker:"hydra-worker-a",operation:"42",claimant:"19"},
      {id:"b",worker:"hydra-worker-b",operation:"43",claimant:"20"}
    ] | .placements |= map(. + {
      profile:"builder",targetStore:$store,
      demand:[{name:"jobs",units:1},{name:("slot-" + .id),units:1}]
    })
  ) | del(.realizationWorkers)' queue.json > fleet.json
nix run .#hydra-scheduler -- reconcile ./fleet.json --once
nix run .#hydra-scheduler -- named-pins ./fleet.json > pins.json
for claimant in 19 20; do
  jq --arg claimant "$claimant" --slurpfile pins pins.json '
    $pins[0] + {warmPool:true,ledger:{
      backend:"named-sqlite",database:.ledger,pool,resourceLimits,
      claimant:$claimant,durableLaunches:true
    }}' fleet.json > "authority-$claimant.json"
done
```

Keep these pins across restarts. Start the two listeners separately on the ledger host. Leave admission paused.

```
nix run .#hydra-realization-worker -- --serve-named-authority authority-19.json 192.0.2.2:50075
nix run .#hydra-realization-worker -- --serve-named-authority authority-20.json 192.0.2.2:50076
```

## Install and bind the release

Use the same cluster and namespace for Helm, kubectl and the scaler. Set `KUBECONFIG` to a single absolute path. The following overrides the test profile's direct trust setting. A successful decision then leaves capacity charged. Enable `trustDirectSuccess` only if successful return establishes whole-attempt quiescence, including all delegated work.

Chart 0.5.0 requires `config.namedAuthority.warmPool: true` on both workers. Keep `warmPool: true` separately on each corresponding authority. The chart’s `warm` flag controls only the initial replica count. The [Downward API](https://kubernetes.io/docs/concepts/workloads/pods/downward-api/) supplies each Pod’s `metadata.uid` in `HYDRA_WORKER_INSTANCE`. The worker reads this variable once at startup. A missing or invalid value prevents serving. Leave both the variable and warm mode unset on ordinary direct workers.

```
export KUBECONFIG=/etc/rancher/k3s/k3s.yaml
chart=deploy/helm/hydra
nodes=(kube1 kube3)
authority=192.0.2.2
history_pin=$(jq -er .history pins.json)
scope_pin=$(jq -er .scope pins.json)
values=(-f "$chart/examples/workers.yaml")
for i in 0 1; do
  w="workers[$i]"
  route="$w.config.namedAuthority"
  values+=(--set-string "$w.hostname=${nodes[i]},$w.image=$image,$w.imagePullPolicy=$pull"
           --set-string "$route.host=$authority,$route.history=$history_pin,$route.scope=$scope_pin"
           --set "$route.trustDirectSuccess=false")
done
helm template hydra-workers "$chart" -n hydra "${values[@]}"
```

### Optional cache and inventory settings

For on-demand staging, extend the same Bash array before installation and inspect the new rendering. Replace the URL and read the trusted public key from a file containing one Nix public key. Use HTTPS outside a protected test network. The worker image includes a CA bundle.

```
cache_url=https://cache.example.org/ci/
cache_key=$(cat /etc/hydra/ci.pub)
for i in 0 1; do
  w="workers[$i]"
  values+=(--set-string "$w.config.launchScopes[0].derivationCache=$cache_url"
           --set-string "$w.trustedPublicKeys[0]=$cache_key")
done
helm template hydra-workers "$chart" -n hydra "${values[@]}"
```

Configure the signer separately on each node’s Nix daemon. Keep `require-sigs` enabled. The chart adds `trustedPublicKeys` to the Pod client’s trust for every scope on that worker. Include any independent keys needed for existing dependencies. Each entry uses a distinct name of ASCII letters, digits, dots, underscores or hyphens, a colon and the padded base64 encoding of 32 bytes. Never supply a secret key. Nix may accept a content-addressed path by its address alone.

The chart disables substitution in the Pod client. Configuring a cache also clears the client’s substituters and disables negative narinfo caching there. These settings do not change the node daemon’s configuration.

To compare the agents’ existing inputs, first configure on-demand staging above. Assign each daemon store a {ref "worker-locality-deployment"}[store identifier] that survives Pod replacement. Change it on store replacement or restore. Keep the same shell for the queue setup below.

```
store_a=store-a-1
store_b=store-b-1
values+=(--set-string "workers[0].config.footprintScope=$store_a"
         --set-string "workers[1].config.footprintScope=$store_b")
helm template hydra-workers "$chart" -n hydra "${values[@]}"
```

To keep both workers available for comparisons from startup, append `values+=(--set 'workers[1].warm=true')` and render again before installation. Also set both workers as baselines in the scaler configuration below. Leave the original settings for a standby that can scale to zero.

### Install and record the Deployment identities

Check the rendered routes and node selectors before installation. Helm's `warm` sets the initial replicas. Provision the ledger, listeners and scaler separately.

```
helm install hydra-workers "$chart" -n hydra --create-namespace "${values[@]}"
kubectl -n hydra rollout status deployment/hydra-worker-a
kubectl -n hydra get deployments,services
```

Record both Deployment UIDs and IPv4 Service addresses, including the cold worker. Bind the scaler to the installed objects and use the Service routes for dispatch.

```
hydra_field() {
  kubectl -n hydra get "$1" -o json |
    jq -er "$2"' | select(type == "string" and length > 0 and . != "None")'
}
ip_a=$(hydra_field service/hydra-worker-a .spec.clusterIP)
ip_b=$(hydra_field service/hydra-worker-b .spec.clusterIP)
uid_a=$(hydra_field deployment/hydra-worker-a .metadata.uid)
uid_b=$(hydra_field deployment/hydra-worker-b .metadata.uid)
test "$ip_a" != "$ip_b"
test "$uid_a" != "$uid_b"
client=$(command -v kubectl)
jq --arg a "$ip_a" --arg b "$ip_b" '
  .realizationWorkers = [
    {claimant:"19",host:$a,port:20070},{claimant:"20",host:$b,port:20070}
  ]' fleet.json > routed.json
jq --slurpfile pins pins.json --arg client "$client" --arg config "$KUBECONFIG" \
   --arg a "$uid_a" --arg b "$uid_b" '
  $pins[0] + {ledger,intervalMs:1000,graceMs:20000,
    kubernetes:{namespace:"hydra",kubectl:$client,kubeconfig:$config},
    workers:[
      {name:"hydra-worker-a",uid:$a,claimant:"19",baseline:true},
      {name:"hydra-worker-b",uid:$b,claimant:"20",baseline:false}
    ]}' fleet.json > pool.json
```

Check the generated addresses and UIDs against the release. Use an absolute executable path for exactly one of `kubectl` or `k3s`. If policy requires `realizationEligibility`, restore it in `routed.json` before admission and supply both updated routes with matching launch scopes and a `metadataStore` accessible to the scheduler. Update any gateway `resultWorkers` from `routed.json`.

### Check eligibility and configure input probes

Budget `realizationWorkers[].timeoutMs` for staging and verification. The default is 5000 ms per worker call. A timeout can leave the outcome uncertain. Publication and authority calls have separate deadlines.

For example, if the scheduler can read the publisher’s directory, add the following policy to the generated routes. Adjust the paths and system to match your installation. Protect the correspondence between this directory and the HTTP cache served to workers.

```
jq --arg store 'daemon?real=/host/nix/store' '
  .realizationEligibility = {
    nix:"/run/current-system/sw/bin/nix",
    nixStore:"/run/current-system/sw/bin/nix-store",
    workers:[.realizationWorkers[] | . + {launchScopes:[{
      key:"builder",originStore:$store,targetStore:$store,
      systems:["x86_64-linux"],storeDir:"/nix/store",
      metadataStore:"file:///var/lib/hydra/cache"
    }]}]
  }' routed.json > eligible.json
mv eligible.json routed.json
```

This policy checks the declared output and system before granting. An agent can still fail to import the closure.

If you enabled both store identifiers, add them to those eligibility routes by claimant and request the comparison before starting the queue.

```
jq --arg a "$store_a" --arg b "$store_b" '
  .realizationEligibility.workers[] |=
    (.footprintScope = ({"19":$a,"20":$b}[.claimant] // error("unknown claimant"))) |
  .workerLocality = {maxOffers:8,timeoutMs:5000}' routed.json > locality.json &&
  mv locality.json routed.json
```

Set `reportAuthority` to a stable label for the ledger to see planning events. Suppose both placements are eligible but B is at zero replicas. If B’s required probe has no reply, the scheduler keeps the first plan. The probe cannot wake B. A grant can still activate B under the normal rules.

This example gives each worker one slot. Even if the shared jobs limit increases, `slot-a` and `slot-b` prevent two simultaneous assignments to the same worker. Keep `perOffer` here. The {ref "worker-locality-checks"}[two-job test] allows both jobs at one store and checks when `perStore` changes the decision.

For two baseline workers set `"baseline":true` for both claimants in `pool.json` and wait for the scaler to report `running` or `activated` for both. If A lacks a shared input that B already has, B can win even when A comes first. Look for `phaseAdvice` equal to `changed` and B in `selections` for that request. Check the actual grant separately. Compare missing uncompressed NAR sizes with {ref "warm-transfer-checks"}[cache response bodies] separately. Verification and imports can fail or repeat.

## Start the scaler and admit work
%%%
tag := "start-scaler-deployment"
%%%

Reserve the three Service selector labels `hydra.io/worker`, `hydra.io/claimant` and `hydra.io/autoscale`. Protect the selectors and the labels on Deployments, Pod templates and Pods. Protect [controller references](https://kubernetes.io/docs/concepts/overview/working-with-objects/owners-dependents/) and the worker environment. Trust the API and admission chain to preserve these bindings and return current, complete lists. A public Pod UID cannot authenticate a caller. Reserve `hydra.io/scale-revision` and `hydra.io/activation` for the scaler. Keep Helm and other controllers from changing the template or replica counts during enrollment.

Run one continuous scaler beside the ledger. Grant it `get` and `patch` on both Deployments and `list` on Pods and `replicasets.apps` in the namespace. The worker needs neither listing permission. Give the scaler exclusive control of replica counts and the {bpref "warm-worker-launch-gate"}[launch gates]. The Nix app supplies SQLite. A standalone executable needs `sqlite` or `HYDRA_SCHEDULER_SQLITE`. Invoke SQLite directly. Each gate write for the current enrollment must finish before that claimant’s next turn, even on error. A wrapper that leaves a write running breaks this ordering.

By default the scaler visits workers in order. To let B poll while A waits for a Deployment read, set `"parallelism": 2` beside `intervalMs` in `pool.json` before startup. Use a positive integer. This setting belongs to the scaler, outside Helm. Keep one process and one enrollment for the roster.

```
nix run .#hydra-scheduler -- warm-pool ./pool.json
```

New gates start closed. Existing gates survive restart. With the original baseline settings, wait before admission for `activated` or `running` for claimant `"19"` and `cold` for `"20"`. A turn can request activation before readiness. A reconciliation error discards idle evidence for that worker. The controller tries it again on the next pass through its lane.

Each {bpref "warm-pool-lanes"}[polling lane] visits its workers in order, then sleeps for `intervalMs` without waiting for the other lanes. The scaler splits the roster into consecutive groups, up to one lane per worker. Allow for concurrent API calls and keep the output streams draining. Track each claimant’s JSON lines separately. A blocked call delays its lane. Shared SQLite, provider or output bottlenecks can stall all lanes. Keep SQLite constraints enabled and preserve released assignments.

Even with parallelism configured, `--once` makes one serial pass and reports failure if any turn fails. It can displace the running scaler for the supplied claimants even if the command then fails on a stale Deployment UID. Enrollment precedes the provider read. For status, use the {ref "warm-worker-inspection"}[inspection command] and the scaler’s logs. Repeated one-shot processes cannot accumulate {bpref "warm-pool-idle"}[idle time].

### Check readiness and admission

After a failed request for zero replicas, check the Deployment and gate again. A lost reply can leave zero desired replicas without a `scaledDown` report. A `cold` report alone does not establish drain. Before requesting a transition from zero to one, the scaler requires current zero counts and an empty Pod list. An initially warm worker may lack the activation label but still needs a verified Ready Pod. Each ready Deployment observation, including during steady service, adds a client command to list Pods and ReplicaSets. The API reads each resource type separately.

A different ready Pod under demand requires a conditional write and a fresh observation. The scaler binds the UID from that fresh read. A previously admitted UID remains eligible until the gate closes or the new binding commits. A container restart within one Pod preserves the UID.

A footprint reply uses the configured store identifier. It does not check Pod admission. Protect both the probe and dispatch routes so that they reach the same store.

Run the {ref "queue-loops-deployment"}[three scheduler loops] from the named queue example with `routed.json` under separate supervision. Provision the gateway and evaluation route separately. Only under the whole-attempt assumption, set `trustDirectSuccess` on each direct evaluator route and `namedAuthority.trustDirectSuccess` on both workers to allow release on success. Otherwise even successful direct executions can leave the pool full.

A grant for `"20"` can wake the second Pod. Keep `execute-realizations` running while its Service has no endpoint. It can retry the held assignment as the Pod becomes available. After settlement and the idle grace it can return to zero.

The {bpref "warm-pool-commit-safety"}[version check] protects the replica update. The {bpref "kubernetes-warm-worker-scaling"}[adapter] relies on ordered reads and conditional writes. Protect templates, configuration and authority routes. Before a change, pause admission, drain all attempts, stop the scaler and fence old workers. Preserve outstanding bindings, including older `daemon` descriptors. A replacement Pod cannot establish that an earlier daemon build stopped. The {ref "warm-worker-checks"}[worker loss scenario] requires the charge to survive.

## Inspecting the warm pool
%%%
tag := "warm-worker-inspection"
%%%

On the ledger host, use the existing configuration for an enrolled pool. The scaler can keep running. Supply absolute paths for SQLite and the ledger. Use trusted clients and a trusted kubeconfig. Allow `get` on Deployments and `list` on Pods and ReplicaSets. Inspection needs no `patch` permission.

```
nix run .#hydra-scheduler -- warm-pool ./pool.json --inspect
```

This {bpref "warm-pool-inspection"}[inspection] makes no enrollment, gate or replica changes. It reads workers serially in configured order, even with parallel polling. A blocked provider can delay later rows. Each JSON line identifies a worker by `claimant` and `name`.

Read the ledger fields first. `epoch` records enrollment for that claimant. It can differ between workers and gives no evidence of scaler liveness. `generation` counts assignments, including released ones. `charged` indicates at least one held assignment. To identify the work, check the claimant’s grants. `admitted` gives the gate’s Pod UID or `null` for a closed gate.

`provider.version` is the Deployment’s resource version. `provider.desired` is true for one requested replica and false for zero. Check `provider.ready` for observed readiness. Compare `admitted` with `provider.serving`. After Pod replacement, a Ready Pod may have a different UID. Check the next scaler turn in the logs. A true {bpref "warm-pool-inspection-match"}[`provider.matched`] means one replica was desired and the two reads named the same Pod. The reads can describe different instants. A match grants no launch permission. Zero desired replicas do not prove drain.

Check the full roster and exit status. A configuration or ledger error stops inspection before any rows. A provider error gives `provider: null` for that worker, a diagnostic and exit status 1 after the pass. A cold worker or a mismatch alone does not cause failure.

With a pressure rule, `pressure.source` identifies the source claimant. For a missing or unusable measurement, `pressure.observation` is `null`. Otherwise the observation includes the sample endpoint `clockUsec`, the rate `cpuMilli` and a `candidate` flag. This flag ignores the running scaler’s startup cutoff and prior watermark. It cannot predict an activation.

## Recover after worker loss
%%%
tag := "worker-loss-deployment"
%%%

Keep delayed deletions confined to the old rollout. A [Pod deletion by name](https://github.com/kubernetes/kubernetes/blob/v1.36.6/pkg/controller/controller_utils.go#L566-L573) can affect a replacement if that name is reused. Prevent name reuse while deletion remains possible. Protect the Service route and fence partitioned listeners. A delayed claim presenting the old UID fails after a different UID is admitted. An earlier dispatch reaching the replacement can still result in a valid claim. Rebinding cannot cancel permission already issued.

After losing a direct worker, keep the same protected ledger and authority route. A request awaiting its first grant has no dispatch to recover. Keep `execute-realizations` scanning held grants with `routed.json`. If you use `--once`, repeat the sweep after a failure. The consumer recovers the original request, generation, operation, claimant, assignment and reservation descriptor including demand. Let the scaler admit the replacement Pod. Keep its launch profile, store and any cache consistent with that assignment.

An empty worker cache can {bpref "named-replacement-bind"}[bind the current dispatch] while the permission is still unused. The permission and dispatch checks are separate reads. Another worker can claim between them. Preparation may repeat and only a fresh successful claim permits submission. If the authority reports a consumed permission, a new direct worker cannot recover the action. Keep unresolved work charged. Neither a failed RPC nor a missing input proves that the permission remains unused or that the daemon has stopped.

The {ref "warm-jobset-checks"}[browser test] supplies the same derivation independently on each worker host. The test fixes its placement lists and orders submissions so that each eligible host already has the derivation when needed. The scheduler does not discover the hosts’ store contents in this setup. A worker starting from zero replicas can use its host’s populated store. Route `resultWorkers` to the corresponding Services if the gateway should request {bpref "scheduled-worker-result"}[worker observations]. After contraction the evaluator’s report can remain visible without a live worker reply.

## Replacing a scaler
%%%
tag := "replace-scaler-deployment"
%%%

Stop the current scaler before replacement. An in-flight command can delay shutdown. Confirm that all lanes and their child processes have stopped or been fenced before takeover. For a version upgrade, first pause admission, drain attempts, fence the old writers and workers, and resolve prior scale requests and deletions. An unmarked worker can still be subject to an earlier deletion. Before upgrading from a version without enrollment checks, drain or fence *all* its SQLite children. An old command could otherwise reopen a closed gate after the upgrade. Preserve the entire writable ledger, including `hydra_resource_worker_scaler`. Never roll back the ledger or reuse an older scaler binary.

Use matching worker, authority, scaler and ledger schema versions. A mixed rollout is unsupported. Migrate the previous warm gate table with its `enabled` column offline, even if empty. Stop all ledger users and fence old listeners, writers and delayed commands. Account for every outstanding permission and take a full backup.

Save the following as `upgrade.sql`. Replace `HISTORY` and both occurrences of `SCOPE` with the trusted 64-digit lowercase hexadecimal pins from the same ledger. Set `db` to the absolute path of that existing ledger.

```
.bail on
BEGIN IMMEDIATE;
CREATE TEMP TABLE verified (ok INTEGER NOT NULL CHECK (ok = 1));
INSERT INTO verified SELECT
  EXISTS (SELECT 1 FROM hydra_resource_reserved_lineage
          WHERE singleton = 1 AND identity = X'HISTORY')
  AND EXISTS (SELECT 1 FROM hydra_resource_worker_scope
              WHERE singleton = 1 AND identity = X'SCOPE')
  AND EXISTS (SELECT 1 FROM pragma_table_list
              WHERE schema = 'main' AND name = 'hydra_resource_worker_gate' AND strict = 1)
  AND (SELECT count(*) = 3 AND sum(
         (name = 'claimant' AND type = 'TEXT' AND pk = 1) OR
         (name = 'scope' AND type = 'BLOB') OR
         (name = 'enabled' AND type = 'INTEGER')) = 3 AND min([notnull]) = 1
       FROM pragma_table_xinfo('hydra_resource_worker_gate'))
  AND NOT EXISTS (SELECT 1 FROM hydra_resource_worker_gate
                  WHERE scope <> X'SCOPE' OR enabled NOT IN (0, 1));
ALTER TABLE hydra_resource_worker_gate DROP COLUMN enabled;
ALTER TABLE hydra_resource_worker_gate ADD COLUMN instance BLOB
  CHECK (instance IS NULL OR length(instance) BETWEEN 1 AND 128);
COMMIT;
```

```
sqlite3 -batch -bail -ifexists -init /dev/null -- "$db" < upgrade.sql
```

Run this once only for that legacy schema. On error stop and investigate the database, pins and schema. The migration closes every gate and preserves scope, enrollment counters, grants, charges and launch records. Restart the updated services and verify each admission before resuming dispatch.

A new enrollment supersedes earlier gate commands only for its configured claimants. Even a failed startup can have committed an enrollment. If another writer wins the counter check, identify the active scaler before retrying. Investigate a missing or exhausted counter in an existing scaler table. Never reset it.

## Warming a standby under load
%%%
tag := "warm-pressure-deployment"
%%%

Add this optional field to `pool.json` to {bpref "warm-pool-pressure-command"}[prewarm] claimant `"20"` when claimant `"19"` has a charge and its dedicated allocation reaches the configured average CPU rate over a measured interval. Choose compatible workers. Give each configured standby at most one rule and keep it outside the baseline. The listed standbys bound how many extra workers pressure can request. A grant can still wake any configured worker.

```
"pressure": [{
  "source":"19", "standby":"20", "minIntervalUsec":1000000, "cpuMilli":800,
  "meter":{
    "sample":"/var/lib/hydra/meters/primary.json",
    "maxAgeUsec":5000000, "persistUsec":3000000,
    "expected":{
      "worker":"hydra-worker-a", "clockId":"BOOT_ID", "incarnation":"INVOCATION_ID",
      "scope":{"provider":"linux-cgroup-v2", "identity":"system.slice/nix-daemon.service",
               "domain":"resourceGroup", "memoryBasis":"charged"}
    }
  }
}]
```

Set `expected.worker` to the source Deployment name. Replace the boot and invocation placeholders using the {bpref "systemd-baseline-export"}[meter provider]. Here the interval must cover at least one second. The rounded-up average must reach 800 milli-threads. At the decision cut the first reading must be at most five seconds old and the last at most three seconds old. The charge need only exist at the separate source check. The sample does not identify which job consumed the CPU.

Each standby has its own rule and watermark. One interval can warm several standbys sharing the same source. The checks can overlap and need not observe the same charge or sample. Warming alone creates neither a placement nor a grant. Each worker still needs its own route, authority and compatible offer.

Run `nix run .#hydra-scheduler -- warm-pool ./pool.json` continuously on the ledger host. Publish complete pairs by atomic replacement of a protected regular file of at most 64 KiB. Keep clocks synchronized and UTC nondecreasing across restarts. The pair may begin before startup but its `lastAtMs` must be strictly later than the controller's startup cut. A preexisting pair therefore normally cannot drive `--once`. A compatible interval with a valid CPU rate consumes its elapsed end time even if the source is uncharged or below threshold. Subsequent intervals may overlap but must advance that end time.

Each successful worker turn prints one JSON object on its own line. The standby’s object includes `pressure.source` and `pressure.cpuMilli`. A numeric rate reports a positive reason to warm for this turn. In that case `pressure.clockUsec` gives the elapsed end time in microseconds on the configured source meter. Match it to the relay’s `clockUsec` for the same meter and incarnation. Two intervals can have the same rounded rate.

A `null` rate means there is no positive signal and the controller omits `clockUsec`. A measured zero, a low rate, an unavailable source, and missing, stale or repeated readings all give this result. Without a rule the field is absent.

One positive reading can start a rollout before the replica is ready. Reopening a closed gate on a later turn requires fresh pressure evidence or a held assignment for that standby. After pressure subsides, the ordinary idle grace and charge checks still apply. Only a grant and a successful guarded claim can authorize a build.

### Supplying a Linux allocation reading

On the source host choose a unit containing the intended allocation. For a dedicated Nix daemon this can be `nix-daemon.service` only if the builds remain in that cgroup or its descendants and unrelated clients are excluded. The worker Pod’s counters miss CPU consumed by the host daemon’s builders. Use a protected configuration such as `/etc/hydra/primary.json`.

```
{"worker":"hydra-worker-a","unit":"nix-daemon.service","intervalMs":1000}
```

Run `nix run .#hydra-phase-collect -- --baseline /etc/hydra/primary.json` on Linux for one observation. The packaged binary also accepts an absolute `systemctl` field or `HYDRA_TELEMETRY_SYSTEMCTL`. The interval is a positive 32-bit wait in milliseconds. Use the actual elapsed timestamps for rates.

Provision the consumer's expected meter independently. Match the configured source worker name and set `clockId` from `/proc/sys/kernel/random/boot_id` on that host. For a socket-activated daemon, start the service first. Require a nonzero invocation ID. Obtain `incarnation` and the cgroup using `systemctl show -p InvocationID -p ControlGroup -- nix-daemon.service`. For `scope`, use `provider` equal to `linux-cgroup-v2`, `identity` equal to the cgroup without the leading slash, `domain` equal to `resourceGroup` and `memoryBasis` equal to `charged`. Recheck these bindings after restart or reboot before changing the trusted configuration.

### Delivering readings automatically
%%%
tag := "baseline-delivery"
%%%

The packaged commands below require Linux on both hosts. Supervise the source and relay separately. The source needs local access to the configured Linux unit. The relay needs a protected connection to the source and exclusive write access to the sample file on the ledger host. Neither needs the scaler’s Kubernetes credentials. The worker chart does not start these processes.

On the source host, bind one {bpref "baseline-sampling-task"}[sampler] to a private IPv4 address and port using the configuration above.

```
nix run .#hydra-phase-collect -- --serve-baseline /etc/hydra/primary.json 10.0.0.12:20075
```

The listener serves cleartext gRPC. Protect the route against impersonation and disclosure and restrict reads to the trusted relay. The {bpref "baseline-latest-exchange"}[reader] asks for the latest complete interval. It cannot select a unit or trigger collection. The first interval takes the configured wait plus collection time. A failed observation clears the source’s previous reading and the source waits one second before retrying. A blocked manager can leave an old reading visible and delay shutdown. Bound manager calls independently.

On the ledger host, provision the private directory named by the rule above for the account running the relay and scaler. Use a filesystem with atomic same-directory rename. Disable any other writer, including the SSH example below. After verifying the meter identity, copy its policy from the first pressure rule into the {bpref "baseline-file-relay"}[relay configuration].

```
umask 077
mkdir -p /var/lib/hydra/meters
jq '{host:"10.0.0.12",port:20075,timeoutMs:2000,intervalMs:500,meter:.pressure[0].meter}' pool.json > relay.json
nix run .#hydra-phase-collect -- --relay-baseline ./relay.json
```

Here the relay checks a two-second deadline and waits 500 milliseconds after each poll. Both settings are positive 32-bit counts of milliseconds. Budget for sampling, transport, publication and scaler polling within the meter’s age limits. Each poll reports JSON with `published`. A replacement also reports `cpuMilli`, `lastAtMs`, `clockUsec` and `intervalUsec`. Add `--once` for one poll with exit status zero only on replacement.

Protect the relay directory and check ownership and permissions on existing directories. Allow one writer per destination and exclude aliases. Require atomic rename within the directory. Reserve names consisting of `.hydra-` followed by exactly 32 hexadecimal digits for staging, ignoring case. Overlapping operations require distinct staging names. The relay requests 16 random bytes for each attempt. Check for abandoned staging files only after stopping every writer in that directory.

A failed source poll or {bpref "baseline-relay-replay"}[repeated reading] leaves the last file untouched. The scaler can still use a fresh, unconsumed reading once. Preserve the file across restarts without rollback. Atomic replacement alone cannot ensure durability after a crash. A malformed file or one bound to another meter stops publication. For a new boot or unit invocation, stop the relay and scaler, verify the new meter independently, configure both processes with the updated identity and a fresh sample path, then restart them.

### Publishing from a one-shot collector instead

Use this alternative only with the continuous relay disabled. For example, provision a fixed, authenticated, read-only SSH command on `primary-meter` that runs the packaged collector with that configuration. After the consumer has started, run the following on its host in a protected directory, as the consumer's account. Repeat serially within the configured age and persistence limits.

```
set -eu
umask 077
dir=/var/lib/hydra/meters
tmp=$(mktemp "$dir/.primary.XXXXXXXX")
trap 'rm -f "$tmp"' EXIT
timeout 10s ssh -T -o BatchMode=yes -o StrictHostKeyChecking=yes primary-meter >"$tmp"
test -s "$tmp"
mv -f "$tmp" "$dir/primary.json"
```

Keep the consumer’s directory private to the trusted writer and reader. Publish only successful complete output by same-directory replacement. A failed refresh leaves the previous observation subject to normal freshness and replay checks. With no usable pressure evidence the controller retains its ordinary demand and idle-grace rules.

The {ref "warm-pressure-checks"}[K3s pressure scenario] uses a dedicated daemon. The {ref "cpu-arbitration-deployment"}[local arbiter] instead requires managed builds with separate execution boundaries. The scaler cannot pause them.

# What needs shared authority
%%%
tag := "shared-authority-deployment"
%%%

A caller addresses a request generation and expects any committed terminal decision to remain readable after a covered failure. An operation that loses its reply has an uncertain outcome. The caller can retry with the same identity and payload or query by generation. A conflict must leave the committed decision intact. The {bpref "recover-committed-completion"}[completion contract] makes the conditions on durability and visibility explicit.

Coordinate changes that jointly determine an observation promised to callers. Examples include one terminal decision per request generation, a release pointer shared by readers, and a quota promised across workers. Partition by request, jobset, or destination where operations commute in their state effects and preserve allowed replies and shared invariants. Different storage keys can still participate in one quota or release condition.

Two controllers can each see a pending generation and acknowledge different terminal decisions. Neither order of those acknowledgments fits the {bpref "sequential-completion-history"}[completion history]. Reserving the last slot in each of two independent pools satisfies both capacity bounds. If those same jobs compete for one shared slot, both grants together violate {bpref "authority-and-capacity"}[the capacity contract]. The bound's scope determines which grants require coordination, even for jobs with independent completion histories.

An evaluator can work from its own input snapshot and replay accepted reports for its invocation. Sharing realization work for the same derivation is optional where separate attempts yield allowed observations. A reuse decision must account for freshness, trust, and any promised cost or attempt attribution. Immutable artifact replicas and caches may have different contents. Establish usability at the requested destination, and coordinate updates to its current pointer under the release policy.

Under the {bpref "notification-contract"}[notification contract], a missed wake-up can delay a reconciliation. A promised obligation remains recoverable. After a send with an uncertain acknowledgment, a replacement may see an obligation as pending even when the receiver already performed its effect. An idempotent effect or stable identity that the receiver can reconcile lets the successor preserve the desired observation on retry. A workflow that exposes intermediate states must preserve the promised observations at those states, including after a crash.

A deployment can make each controller host replaceable while keeping a logical authority for each shared invariant. Specify what callers can observe during failover, which exposed decisions survive within the covered fault model, and under which recovery and connectivity assumptions outstanding work progresses.

# Persistence and authority promotion
%%%
tag := "promotion-deployment"
%%%

:::group "deployment-refinement"
Deployment and recovery refinements
:::

The completion authority records request generations, terminal decisions, and any receipt and pending-work observations promised by the workflow. A relational transaction, a durable conditional update to a key-value record, or a replicated journal can provide that authority if its operations admit the same histories under the covered fault policy. When the adapter stores a grant and its recoverable dispatch separately, it must preserve the promised observations across failures between updates. A scheduler can derive pending work from the durable state. Changing implementations in a running installation also requires an initial-state interpretation that preserves outstanding work and previously exposed decisions. See {bpref "backend-substitution"}[backend substitution].

:::group "authority-promotion"
Authority promotion
:::

:::theorem "protected-authority-promotion-history" (parent := "authority-promotion") (lean := "Hydra.AuthorityPromotion.State.served_prefix_of_steps, Hydra.AuthorityPromotion.State.old_epoch_fenced, Hydra.AuthorityPromotion.terminal_read_survives, Hydra.AuthorityPromotion.completion_receipt_survives, Hydra.AuthorityPromotion.evaluation_report_survives, Hydra.AuthorityPromotion.evaluation_seal_survives, Hydra.AuthorityPromotion.received_does_not_mean_applied")
In the journal model, a successor may serve authoritative reads only from an applied snapshot extending the protected observations. A former epoch cannot append or serve new authoritative reads once replaced. Repeated promotion preserves covered decisions, grant receipts, reports, and seals. A standby can receive the deciding command while its applied snapshot still reads pending.
:::

See {bpref "protected-decision-recovery"}[decision recovery] for what a protected terminal read establishes about the original invocations and later retries.

A deployment can also interpret a compacted or per-key backend as a covered authoritative snapshot. The {bpref "scoped-completion-substitution"}[scoped completion law] uses exact entries and first receipt observations at the same cut. The deployment still establishes which clients can obtain those observations, physical exclusion of the old authority, and legal histories for writes and cross-key operations.

:::theorem "authority-handoff-history" (parent := "authority-promotion") (uses := "protected-authority-promotion-history") (lean := "Hydra.AuthorityHandoff.State.refines, Hydra.AuthorityHandoff.State.Step.epoch_change_requires_publish, Hydra.AuthorityHandoff.State.cached_route_fenced, Hydra.AuthorityHandoff.State.authorized_reply_survives, Hydra.AuthorityHandoff.State.withdrawal_leaves_cached_route")
Withdrawal stops issuing the old route. A client can retain a route issued earlier, or receive it late, and use it to authorize a reply while admission drains. Closing the epoch protects a final cut and permanently excludes old commits and reply authorization. A reply authorized before closure can arrive later, and every later authoritative snapshot extends its protected prefix. The epoch changes only when publication opens the successor. Forgetting admission gives a legal journal history.
:::

:::theorem "promotion-coordinator-guard" (parent := "authority-promotion") (uses := "protected-authority-promotion-history") (lean := "Hydra.Completion.Promotion.run, Hydra.Completion.Promotion.verify_receipt, Hydra.Completion.Promotion.VerifiedPromotion.denotesCanPromote")
The controller reserves the route while it obtains a fence on the old writer, verifies that the candidate applied the final watermark on the same lineage, and confirms activation. A stable endpoint can designate a new epoch. The proof interprets checked evidence as the model's promotion precondition when watermark comparison implies journal prefix, and the fence covers the observations already exposed. The deployment must establish these premises and exclude stale operations on already-routed connections.
:::

:::definition "promotion-route-authority" (parent := "authority-promotion") (uses := "promotion-route-history") (lean := "Hydra.Completion.PromotionRoute.Store")
Independent clients use one conditional authority per routing scope. Reservation compares the exact predecessor and watermark and withholds the route. Publication changes that view and records the first exact receipt in the same commit. Resolving a writer from an active view still requires admission at that writer. Loss of the route authority supplies no new routing observation.
:::

:::theorem "fenced-route-refinement" (parent := "authority-promotion") (uses := "authority-handoff-history, promotion-coordinator-guard") (lean := "Hydra.Completion.Promotion.Fence.denotesClose, Hydra.Completion.Promotion.VerifiedPromotion.denotesPublish, Hydra.Completion.Promotion.lineage_name_without_prefix")
A verified applied cut for the closing epoch defines the fenced state. An exact checked installation from that state defines publication, preserving the fence's protected prefix and installing the journal observed on the candidate. Equal lineage names and an increasing offset can compare divergent histories if the names fail to bind the journal prefix. The deployment must verify the checkpoint against the applied journal, linearize closure with commits and reply authorization at the resource, and keep candidate admission closed until route publication.
:::

## Protect a shared writer or a partitioned service

:::theorem "shared-writer-promotion-cut" (parent := "authority-promotion") (uses := "fenced-route-refinement") (lean := "Hydra.Completion.Promotion.SharedWriter.check, Hydra.Completion.Promotion.SharedWriter.Prepared.permits_all, Hydra.Completion.Promotion.SharedWriter.check_rejects_omission, Hydra.Completion.Promotion.SharedWriter.scope_fence_does_not_cover_shared_writer")
One physical writer switch affects every authority scope on that writer. Check pre-activation evidence against the frozen inventory of affected scopes. Each scope must occur once with its exact request, fence, and applied candidate observation. If these cuts denote closed scopes and applied journal prefixes, every scope has the journal precondition for promotion. An omitted scope can retain a valid old route and have a protected prefix absent from the candidate, even when another scope is ready.
:::

:::theorem "shared-writer-deployment-refinement" (parent := "deployment-refinement") (uses := "shared-writer-promotion-cut") (tags := "open-obligation")
*Open obligation.* A deployment with a shared writer must retain the inventory and bind it to one physical promotion and candidate. It freezes membership through activation, excludes all old commits and newly authorized replies in that inventory, and verifies coverage against the same successor. Independent scopes can publish their routes separately once the shared writer switches. A cross-scope observation needs protection at its own authority scope.
:::

:::theorem "partition-promotion-cut" (parent := "authority-promotion") (uses := "fenced-route-refinement") (lean := "Hydra.Completion.Promotion.PartitionFence.Acknowledgements.close_freezes, Hydra.Completion.Promotion.PartitionFence.Acknowledgements.cut_covers_authorized, Hydra.Completion.Promotion.PartitionFence.Sources.fence, Hydra.Completion.Promotion.PartitionFence.missing_exclusion, Hydra.Completion.Promotion.PartitionFence.verified_promotion_covers_authorized")
An acknowledgement authority retained away from the writer protects the position of each authoritative reply before delivery. Closing it freezes an exact cut that covers every earlier authorized reply, including an observation still in flight. The coordinator also requires independent, durable exclusion of the exact old incarnation. Successful activation covers the frozen cut on the applied successor. A missing exclusion leaves promotion unconfirmed.
:::

:::theorem "partition-promotion-provider-refinement" (parent := "deployment-refinement") (uses := "partition-promotion-cut, database-failover-refinement") (tags := "open-obligation")
*Open obligation.* The deployment must implement the durable acknowledgement gate for every authoritative read and write, validate its reported positions against replayable data retained off the old writer, and bind the execution fence to the exact incarnation across restarts. The successor has to prove applied coverage independently of both witnesses. The current direct PostgreSQL adapter requires an applied cooperative close marker from the old writer. A separate partition adapter needs the independent witnesses at its activation boundary.

The {ref "partition-fence-fixture"}[static pair fixture] exercises the partition boundary with a separate acknowledgement register and exclusive process supervisor. A deployment still has to establish the same observations under its own failure model.
:::

:::theorem "database-failover-refinement" (parent := "deployment-refinement") (uses := "persistence-contract, backend-refinement, recover-committed-completion, fenced-route-refinement") (tags := "open-obligation")
*Open obligation.* Fix the failures covered by the persistence contract. Interpret successful reserve, resolve, and authoritative read operations across a change of authority as a legal history of the generation-keyed interface, respecting real-time order. Exclude new authoritative writes by the replaced authority. Preserve each decision already exposed by an authoritative read, including a decision whose resolution reply was lost. A read of success followed by a read of pending for the same generation after failover violates the history. Retrying an interrupted resolution of a reserved generation can commit the still-pending decision, confirm an existing matching decision, or report a conflict.
:::

## PostgreSQL as one implementation

The existing Hydra module accepts a PostgreSQL URL, and its local provisioning applies only to the default local URL. A hosted service can supply that engine once the access and required extensions are configured. The evaluator and queue runner still have their respective ownership requirements. [Hydra database configuration](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/web-app.nix#L60-L75) [Local database provisioning](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/postgresql.nix)

For example, RDS PostgreSQL Multi-AZ DB instances maintain a synchronous standby in another Availability Zone and change DNS on promotion. The client has to reconnect and use the current writer for authoritative reads. PostgreSQL's synchronous WAL flush and standby replay provide different visibility guarantees. Read-after-commit at a standby needs the requisite replay and a fresh snapshot. [RDS Multi-AZ instances](https://docs.aws.amazon.com/AmazonRDS/latest/UserGuide/Concepts.MultiAZSingleStandby.html) [RDS failover and DNS](https://docs.aws.amazon.com/AmazonRDS/latest/UserGuide/Concepts.MultiAZ.Failover.html) [PostgreSQL commit settings](https://www.postgresql.org/docs/18/runtime-config-wal.html#GUC-SYNCHRONOUS-COMMIT) [PostgreSQL hot standby](https://www.postgresql.org/docs/18/hot-standby.html)

### Direct PostgreSQL handoff

:::definition "postgres-transaction-gate" (parent := "authority-promotion") (uses := "fenced-route-refinement") (lean := "Hydra.Completion.Postgres.Gate.transaction, Hydra.Completion.Postgres.Gate.close, Hydra.Completion.Postgres.openRoutedStore")
The routed completion adapter holds a share lock on a writer incarnation for the lifetime of each authoritative transaction. Closing the gate takes the conflicting lock. The close waits for already admitted transactions and commits an exact operation marker before sampling the retained WAL cutoff. Old connections must acquire admission for every transaction and fail once the gate closes. The adapter returns SQL observations only after their transaction commits.
:::

:::definition "postgres-routed-transaction" (parent := "authority-promotion") (uses := "postgres-transaction-gate") (lean := "Hydra.Completion.Postgres.routedTransaction, Hydra.Completion.Postgres.Gate.admissionStatement")
The reusable transaction port resolves a writer for each call and checks that incarnation in the transaction that performs the SQL. Reads take the same admission lock as writes. SQL travels over standard input, including large registry payloads. The scoped service binding supplies the client and connection environment. A pending route or a cached route for a closed incarnation supplies no application result.
:::

:::definition "postgres-route-authority" (parent := "authority-promotion") (uses := "promotion-route-authority") (lean := "Hydra.Completion.PromotionRoute.Postgres.openNamed, Hydra.Completion.PromotionRoute.Postgres.observeNamed")
Separate gateway or coordinator clients can call a shared route authority. This implementation locks the scope for reservation and publication, checks the full operation identity, and returns the first publication receipt after commit. Each route transaction checks the configured system identifier and database and rejects read replicas. The supplied transaction provider must itself preserve acknowledged route history and admit at most one authority writer across its covered failures. Keep that service available independently of the data writer being promoted.
:::

:::theorem "postgres-route-provider-refinement" (parent := "deployment-refinement") (uses := "postgres-route-authority, promotion-route-history, fenced-route-refinement") (tags := "open-obligation")
*Open obligation.* Relate each scope's committed PostgreSQL transactions to the route history, including overlapping clients, missing responses, and any covered loss of the route service's writer. Recover the same pending reservation or first installed receipt after a lost reply. Preserve route withdrawal and predecessor comparison across that service's own failovers. Interpreting the ensuing publication as a valid data-writer change still requires the data writer's independent fence and applied-prefix evidence.
:::

:::definition "postgres-direct-promotion" (parent := "authority-promotion") (uses := "postgres-transaction-gate, promotion-coordinator-guard, promotion-route-authority") (lean := "Hydra.Completion.Postgres.Promotion.backend, Hydra.Completion.Postgres.Promotion.directFork?, Hydra.Completion.Postgres.Promotion.release, Hydra.Completion.Postgres.Gate.cutoffQuery, Hydra.Completion.Postgres.Gate.stageCandidate")
For a primary and its direct physical standby, promotion checks the cluster system identifier, the configured source timeline, and the precise applied close marker. The standby must replay the cutoff record itself before changing roles, so it can recover that cutoff after promotion if the old SQL endpoint becomes unavailable. After promotion the adapter checks the new timeline's direct-parent history, bounds coverage by the parent fork point, and stages the cutoff with the new epoch. The candidate can become a PostgreSQL writer while application admission remains closed. A fresh coordinator can retry after promotion, staging, or route publication. Opening admission requires the retained route receipt.
:::

Run `nix run .#hydra-postgres-promote -- provision ROUTE_DB PLAN_JSON` to initialize the gate and bind the initial route. Then run `nix run .#hydra-postgres-promote -- promote ROUTE_DB PLAN_JSON` and retry with the same plan if the response is lost. The plan supplies `old` and `candidate` libpq connection strings, the numeric `systemId` and `sourceTimeline`, and a `request` with `scope`, `operation`, `expected` and `candidate` writer/epoch records, and a `watermark` whose lineage is `postgres:<systemId>` and offset is the protected WAL position in bytes. Keep credentials in libpq configuration. Use a direct standby pinned to the named source timeline and give the promotion administrator access to the gate, the control and WAL observation functions, the new timeline history, and promotion.

This adapter covers one authority scope on a dedicated PostgreSQL pair. All authoritative reads and writes for that scope must use the gate. The application routes through the active view of its chosen authority. The adapter may open application admission after publishing the route, so an acquired route can be temporarily unavailable. The gate closes a row for one scope, and the physical promotion changes the writer for the cluster, including its other databases. A shared pair needs the {bpref "shared-writer-deployment-refinement"}[shared-writer refinement]. Within one database, a common gate held by all participating transactions could freeze admission and membership together. A row in one database cannot directly lock transactions in a different database.

Recovery from an applied cutoff assumes that the old durable gate stays closed through restart, the candidate retains the applied history, and the route ledger remains available. Automatic reparenting, arbitrary restoration, and competing promoters require additional deployment controls. If neither the old endpoint nor the candidate can establish the exact close and cutoff, the route stays pending. Promotion without an already-established cooperative close requires independent evidence of old-writer exclusion and a protected cutoff retained away from the old writer.

The plain completion store uses the dedicated route adapter. The {bpref "postgres-routed-launch-authority"}[routed launch adapter] combines registration, recovery, capacity, and completion behind one gate when configured in both processes. See the {ref "routed-realization-deployment"}[routed gateway and worker configuration]. Evaluator journals and managed failover have their own deployment obligations. [PostgreSQL timeline history](https://www.postgresql.org/docs/17/continuous-archiving.html#BACKUP-TIMELINES) [PostgreSQL row locks](https://www.postgresql.org/docs/17/explicit-locking.html#LOCKING-ROWS)

# Replicated controllers
%%%
tag := "replicated-controllers-deployment"
%%%

A deployment with two controllers can use a shared backend for conditional assignment and completion. A request generation identifies the request being resolved. An assignment limits which work may propose a decision for that generation, and an operation identity identifies a retry when the workflow promises the original receipt. Controllers can obtain authority through a fenced active/passive arrangement or claim work independently in disjoint scopes.

For cluster examples, see the {ref "kubernetes-helm-deployment"}[Helm chart]. For a controller that can exit between requests, see {ref "short-controller-deployment"}[recoverable dispatch].

## Failure domains in the current deployments

The local bundle colocates orchestration and durable state. Gateways using the shared PostgreSQL registry can recover exact trigger identities and jobset invocations while its authority remains reachable. Their recovery sweep can rebuild its local scan position from registered work. For {bpref "gateway-read-after-retry"}[retry and detail reads] after a writer change, protect the original registration and serve both lookups from applied histories covering it. A latest read can show a newer invocation for that jobset. Frontend readiness alone cannot establish this lower bound.

A routed gateway and detached worker can consult the same {bpref "postgres-route-authority"}[independent PostgreSQL route authority] from separate hosts. Preserving the route service across host loss remains a deployment obligation. A cooperative data-writer handoff needs the old close and its protected cutoff on the successor. The separate partition fixture exercises an independent fence and an independently retained cutoff under its stated premises.

The evaluation endpoint in the packaged app owns a local SQLite journal. Trigger and execution records on shared PostgreSQL can retain a selected producer identity, while observing that producer's accepted prefix still depends on journal availability. The headless admission queue uses local SQLite for its cursor and grant proposals. Its planner RPC computes advice from a supplied snapshot and can run on any eligible replica. The managed worker can recover grants and capacity holds through routed PostgreSQL, while the physical execution and quiescence evidence depend on its launch boundary. Retained gateway publication uses a local evidence ledger and retention root in the current composition.

An HA deployment needs ingress that can reach surviving orchestration replicas and an available conditional authority in each shared scope. Evaluator journals and worker occurrence records also need recovery where running work is promised to survive. gRPC makes those roles callable from other hosts. Replica placement, protected history, and fencing determine which host failures the composed deployment can cover.

### Test discovery after losing a host

Check both routing to a surviving gateway and discovery of its replacement. A proxy can keep forwarding to a known backend while its controller is down. When a replacement pod gets a new address, ingress must learn that address and stop using obsolete endpoints. Keep the endpoint watcher and its route to the proxies available across the same host losses as the database and application.

For the combined gateway and writer outage, the {ref "kubernetes-failure-checks"}[Kubernetes fixture] uses two Envoy Gateway controllers in addition to two traffic proxies. The fixture deliberately elects the controller on the writer’s host. After host loss, require the original peer on `kube4` to take over and renew the same Lease. Only those two nodes are eligible in this test. Provision additional eligible capacity if the deployment must restore controller redundancy after losing a node.

Replace the last warm frontend with a pod at a new IP address. Retry the original trigger through the unchanged ingress. A successful retry before replacement could miss a stale route. Check the same request and assignment across failures so a new successful run cannot stand in for recovery of an accepted one.

## Remote scheduling from short-lived controllers
%%%
tag := "short-controller-deployment"
%%%

A serverless invocation or an on-premises scheduled process can accept requests, reconcile pending work, or handle results. Evaluation and realization can run remotely in independent worker pools or draw from shared resources. Evaluation runs against its accepted input observation. An accepted report can justify realization before that evaluator finishes. Workers supply the process lifetimes and store capabilities required by their work. These examples assume a trusted transport for role, invocation, and assignment identities. See {bpref "early-job-admission"}[early admission] and {ref "candidate-nix-backends"}[candidate worker and store capabilities].

After a controller exits, a successor needs durable evidence for the observations the workflow promised. This can include outstanding jobset requests, attributable report positions and coverage, a committed resume cursor, current assignments and their work descriptors, retry receipts, and terminal decisions already exposed. A wake-up can prompt reconciliation against that evidence. Compare an assignment and record its accepted successor at the authority for its generation. Where evaluation and realization compete for a shared limit, check and install their reservations under the same capacity authority. Independent scopes can advance independently. An obsolete assignment can leave a worker running, so a bound on actual execution must count that work until it ends. See {bpref "scoped-reservation"}[scoped reservation] and {bpref "current-dispatch-keys"}[current dispatch inventory].

The current Lean sweep reads one inventory of already granted generations, rechecks each current dispatch, and bounds concurrent attempts within that invocation. The {bpref "selection-registration-interface"}[registration inventory] can recover accepted realization intents before their first grant. The {bpref "unit-reserved-completion-store"}[unit-slot ledger] can check and record one hold per successful grant across concurrent callers. Two sweeps can still start the same held assignment. A physical concurrency guarantee depends on the worker's authority to launch or adopt one execution for that hold, or on obtaining another charge for a distinct start. Integration with the scheduling policy and eventual service across controller loss remain deployment obligations. See {bpref "bounded-dispatch-reconciliation"}[the bounded reconciliation implementation].

A decision based on an attempt report must check the report's authority at the decision transition. A transition that incurs a dispatch or delivery obligation must leave enough durable evidence to recover that obligation after a covered failure. If a controller records an assignment without enough information to dispatch it and crashes before a separate enqueue, its replacement can leave the request stuck. An outbox committed with the assignment can preserve the obligation. Polling a committed assignment with the requisite work parameters and settlement evidence can recover the same obligation.

:::theorem "recoverable-dispatch-refinement" (parent := "deployment-refinement") (uses := "recoverable-dispatch, replay-unacknowledged-delivery, authority-and-capacity") (tags := "open-obligation")
*Open obligation.* Relate a successful claim to one authoritative transition that incurs a recoverable dispatch obligation. Reconstruct outstanding dispatches from the durable projection after a covered failure, including a crash before the first send. Retrying one obligation preserves its authorized scope and its logical capacity reservation where promised. If an effect can succeed before its acknowledgment is recorded, establish that replay preserves the promised effect observation. Show eventual dispatch under explicit assumptions about authority availability, worker readiness, and fair retry.
:::

### Fence stale publication attempts

Hydra's builder can already send NAR bytes directly to an S3 endpoint. The controller still coordinates publication. On recovery, establish which derivation and output closures are available in each destination, retain their roots for the promised interval, and reconcile log and manifest publication. Staging immutable objects permits repeated transfers while the mutable publication is guarded separately. [Builder upload](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/state.rs#L1308-L1370) [Uploader recovery](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/uploader.rs)

A paused controller can send an old publication after a successor has published. Make the observation authoritative at a conditional pointer update over immutable staged artifacts, or have the destination enforce its own fencing token for the resource. Register the higher token before the new assignment takes effect at that destination. Validate the token and apply the mutable update in the same destination operation. A precheck in the controller leaves a window for a delayed request, and a write to the ledger alone leaves an external destination unaware of the successor. [Burrows, The Chubby lock service, section 2.4](https://www.usenix.org/legacy/event/osdi06/tech/full_papers/burrows/burrows_html/index.html)

:::definition "destination-publication-authority" (parent := "deployment-refinement") (lean := "Hydra.Fencing.State, Hydra.Fencing.State.install, Hydra.Fencing.State.publish")
The state of one mutable destination records its authorized epoch and the value visible to readers. An authority install advances the epoch monotonically. A guarded publication updates the observed value only when its epoch equals the installed epoch. The model treats authority installation as a trusted destination operation.
Release order is a separate promise. A delayed publication under the current epoch can still replace a newer release. A policy that promises monotone releases needs the destination to compare the releases when it updates the pointer.
:::

:::theorem "stale-publication-preserves-state" (parent := "deployment-refinement") (uses := "destination-publication-authority") (lean := "Hydra.Fencing.State.stale_after_install")
Once a destination installs an epoch, a publication with an older epoch leaves its entire state unchanged after any finite sequence of authority installs and guarded publications.
:::

:::theorem "precheck-does-not-fence" (parent := "deployment-refinement") (uses := "destination-publication-authority") (lean := "Hydra.Fencing.precheck_does_not_fence")
An earlier check can authorize an old assignment. After a successor installs its epoch and publishes a different value, the old assignment's delayed unconditional write can change the observed value. Applying that write through the destination's guard preserves the current state.
:::

:::theorem "mutable-publication-refinement" (parent := "deployment-refinement") (uses := "destination-publication-authority, precheck-does-not-fence, publication-acknowledgment-refinement") (tags := "open-obligation")
*Open obligation.* Relate a mutable name update to the authoritative observation at its commit point. The update must preserve the destination's epoch and release-order policy. If a required artifact becomes unusable between validation and the name update, the acknowledgment must still justify the specific publication observation it promises.
:::

### Check the combined recovery argument

:::theorem "replicated-controller-refinement" (parent := "deployment-refinement") (uses := "guarded-outcome-refinement, recoverable-dispatch-refinement, completion-session-refinement, mutable-publication-refinement") (tags := "open-obligation")
*Open obligation.* Interpret the observations made through replicas as legal request histories and destination observations at their declared scopes. After a replacement assignment takes effect, a delayed report from the old assignment leaves terminal decisions unchanged. Once a successor's fence is installed at an external destination, delayed publication under the old fence leaves the current published value unchanged. Check any additional shared invariant across those scopes. Progress requires an available authority and destination, reconnection, and fair retry or polling. A deployment that survives replacement of the persistence authority additionally needs the {bpref "database-failover-refinement"}[authority promotion refinement].
:::

:::proof "replicated-controller-refinement" (uses := "stale-publication-preserves-state, guarded-completion-preserves-decisions")
Relate effective destination transitions and guarded decisions to their respective models. Show that the deployed transactions and external destination checks preserve the needed relations through retries and replacement. Apply the proved preservation laws only after establishing these correspondences.
:::

The completion VM fixture kills a controller after its terminal decision commits and before it replies, then recovers through a fresh process using PostgreSQL or SQLite. It also runs the {bpref "postgres-guarded-completion"}[guarded PostgreSQL adapter] on two controller guests. Two claims contend for the same row and produce one grant. Two further cases run the old worker's resolution and a replacement assignment in each lock order. Resolution first fixes the terminal decision. Replacement first makes the old report stale.

The native gRPC restart scenario interrupts a committed grant's reply and recovers the original receipt and current dispatch from a fresh server process using the same PostgreSQL writer. This exercises the {bpref "postgres-recoverable-grants"}[recoverable grant adapter] with real protobuf requests. The {bpref "completion-session-refinement"}[session refinement] and database promotion proof remain open.

The PostgreSQL fixtures use the {bpref "sqlite-promotion-route"}[SQLite route authority]. One fences a restricted application role and verifies refusal after old-writer restart. The {bpref "postgres-direct-promotion"}[direct-handoff fixture] exercises the transaction gate, a former writer's in-flight commit, a standby that has received but not applied the cutoff, the closed candidate before route release, and cached-route rejection after restart. A coordinator that cannot reach the old writer leaves the route pending while PostgreSQL remains available on the old host. Cross-deployment correspondence and conditional effects at mutable destinations remain open.

# Recovery in Rust and Perl Hydra

The evaluator clears every jobset's start marker when it starts. A second evaluator could clear an active peer's marker. The NixOS module currently co-locates the evaluator and web service for Perl helpers, configuration, shared store access, and roots.

The queue runner acquires a local filesystem lock and clears busy state at startup. Worker registrations, message queues, and assignments are held in the runner process. When a builder loses its tunnel, the runner requeues work and the builder attempts to abort active builds. These mechanisms allow recovery with one owner, and a replacement controller needs to recover or replace that ownership explicitly. [Evaluator startup](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/evaluator.rs#L93-L109) [Jobset reset](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/queries.rs#L433-L442) [NixOS evaluator](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/evaluator-module.nix#L60-L69) [Queue runner startup](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/main.rs#L89-L100) [Machine state](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/machine.rs#L571-L607) [Builder tunnel loss](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/main.rs#L51-L57)

## Service lifecycle
%%%
tag := "service-lifecycle"
%%%

The flake exports a NixOS module bundle with seven configurable components and a NixOS container system that imports the bundle and an Apache reverse proxy. The modules generate units, configuration files, service accounts, and working directories. The `hydra-init` oneshot initializes the schema or applies migrations at startup. With the default database URL, the module also provisions local PostgreSQL and orders `hydra-init` after its setup. [Module bundle and proxy](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/default.nix#L80-L113) [Container system](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/flake.nix#L270-L294) [Database initialization unit](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/postgresql.nix#L43-L111) [Schema script](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/script/hydra-init#L20-L74)

* `hydra-server`, `hydra-evaluator`, and `hydra-notify` require successful initialization. The web process inherits a listening socket. The evaluator starts its input helpers and evaluation subprocesses, and systemd runs `hydra-evaluator --unlock` after it stops. The notifier uses the queue runner's service account for shared log access. [Web units](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/web-app.nix#L257-L303) [Evaluator unit](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/evaluator-module.nix#L180-L225) [Evaluator subprocesses](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/evaluate.rs#L245-L290) [Notifier unit](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/notify-module.nix#L57-L85)
* The queue runner requires the local Nix daemon socket and inherits separately named REST and gRPC listening sockets. The builder requires a local Nix daemon and connects outward to its configured queue runner. The WebSocket service inherits a TCP or Unix socket. The ad-hoc dispatcher accepts Nix connections on a group-restricted Unix socket, submits build requests to Hydra, and proxies store reads and uploads to its upstream store. The queue runner, WebSocket service, and ad-hoc dispatcher order startup after `hydra-init` when it is scheduled. [Queue runner and sockets](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/queue-runner-module.nix#L327-L462) [Builder unit](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/builder-module.nix#L180-L234) [WebSocket units](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/ws-server-module.nix#L90-L173) [Ad-hoc units](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/ad-hoc-module.nix#L93-L195) [Ad-hoc dispatch and proxy](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-ad-hoc/src/handler.rs#L33-L48)
* The seven component daemons use `Restart=always`. Configuration changes restart services such as the evaluator and builder. The queue runner reloads on SIGHUP. Separate timers refresh GC roots twice daily and compress older build logs on Sundays. A stats process starts at the multi-user target. [Queue runner reload](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/queue-runner-module.nix#L344-L391) [GC roots and stats](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/web-app.nix#L305-L339) [Log maintenance](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/notify-module.nix#L88-L106)

Every five minutes the evaluator and queue runner timers check available bytes on the local `/nix/store` filesystem. The script stops an active service below its configured threshold, writes a marker under `/var/lib/hydra`, and requests a restart for a marked service once free space exceeds the threshold by 10 GiB. The script leaves listening sockets in place, so incoming traffic can still request queue runner activation. Admission against a shared capacity limit needs its own authoritative check. [Evaluator timer](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/evaluator-module.nix#L228-L239) [Queue runner timer](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/queue-runner-module.nix#L465-L476) [Disk guard](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/check-space.sh#L1-L17) [Socket activation](https://www.freedesktop.org/software/systemd/man/latest/systemd.socket.html)

The builder reports systemd readiness after spawning its connection task. The stream version check and worker registration occur later. A scheduler that needs an eligible execution endpoint must observe the relevant worker capability at admission. [Builder startup](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/main.rs#L24-L33) [Builder registration](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/grpc.rs#L351-L365)

A focused NixOS VM probe confirmed the low-space unit interaction. It uses the shipped guard and named sockets, a substitute service executable, and an artificial threshold. The guard stopped the service and left the low-space marker. Traffic on either inherited socket launched a fresh service invocation while the marker was still present.

The repository also provides Foreman shell scripts for development and a launchd module for the Darwin builder. Whatever starts a process, each role must recover the observations its workflow promises. Examples include an attributed report prefix, committed registrations and grant receipts, outstanding dispatches, held allocations, exposed decisions, and retained artifacts. A replacement must establish current authority at every guarded effect. Progress after a missed timer or lost notification requires an available authority, a willing worker, and a fair reconciliation path to the durable obligations. See the {bpref "durable-evaluation-journal"}[evaluation journal], {bpref "assignment-grant-recovery"}[grant recovery], and {bpref "recoverable-dispatch-refinement"}[dispatch recovery]. [Development process file](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/Procfile#L1-L10) [Darwin builder](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/darwin-modules/builder-module.nix#L173-L223)

The {ref "verification"}[Lean VM fixtures] supervise test producers, journal servers, and controllers with systemd to exercise selected restart paths. The current module bundle deploys Rust and Perl Hydra. A production NixOS module for the Lean services remains open.

## Legacy store transfers
%%%
tag := "legacy-store-transfers"
%%%

The jobset evaluator fetches inputs into the coordinator's Nix store and runs `nix-eval-jobs` there. The evaluator and queue runner use the same local store in the NixOS deployment. Evaluation writes derivations and registers roots. Ingestion records job names, derivation and output paths, and build metadata in PostgreSQL. The runner reads the actual derivation from the shared store when it schedules the build. Independent evaluator and runner stores would need a handoff for the derivation and its references. [Coordinator topology](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-manual/src/architecture.md#L14-L40) [Evaluation and roots](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/nix_eval_jobs.rs#L433-L450) [Build records](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/ingest.rs#L117-L145)

The runner resolves derivation inputs to concrete store paths and sends the derivation identity and a typed `Basic` derivation in `BuildMessage` over Hydra's `OpenTunnel` RPC. The builder asks `FetchRequisites` for the input paths available from the runner, checks and roots its local copies, and may try configured substitutes for source paths. `FetchPaths` transfers the remaining paths in that list. A cache-only input may still need substitution during realization. The builder passes the resolved derivation to its own Nix daemon's `buildDerivation`. This exchange uses Hydra's own gateway protocol. See {ref "candidate-nix-backends"}[candidate backends] for the separate `nix-grpc-store` interface. [Input resolution](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/mod.rs#L908-L926) [Gateway RPCs](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/proto/v1/streaming.proto#L13-L26) [Build message](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/proto/v1/streaming.proto#L129-L145) [Worker staging](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/state.rs#L885-L988) [Cache substitution](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/state.rs#L1456-L1468) [Daemon invocation](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/state.rs#L414-L430)

`FetchPaths` and the usual return path through `BuildResult` carry path metadata followed by compressed Nix archive (NAR) bytes. Each receiver imports paths into its daemon one at a time, so interruption can leave a partial transfer. The runner can publish outputs from its store to a configured destination. With presigned S3 uploads, the builder sends the NAR bytes directly to the destination. The runner still issues upload URLs, completes multipart uploads, and publishes cache metadata. Build logs and the `CompleteBuild` summary still use gRPC. [NAR framing](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/proto/v1/streaming.proto#L156-L180) [Sequential import](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/crates/store-transfer/src/import.rs#L67-L105) [Configured destination](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-manual/src/architecture.md#L56-L69) [Direct upload reports](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/state.rs#L1318-L1370) [Cache publication](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/server/grpc.rs#L881-L934)

The worker roots its inputs and outputs through a daemon connection for the build. A replacement topology needs to establish which exact artifacts and transitive references are usable when the worker consumes the inputs and when callers observe publication. A returned path identifies a candidate object. Any promise that callers can use it later also needs evidence of retention at the requested destination. See the {bpref "resolved-store-observation"}[destination observation] and {bpref "store-retention-versus-closure"}[retention law]. [Worker roots](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/state.rs#L512-L521)

# Candidate evaluator stores and realization services
%%%
tag := "candidate-nix-backends"
%%%

An evaluation can register its derivation in one store, a worker can realize it in another, and a caller can request a usable result at a third. Each handoff needs evidence for the selected object identities and their references. Backend names and URLs locate possible objects. A stable root may still refer to an address that resolves to different artifacts in two stores. Publication needs a coherent observation of the accepted closure at the requested destination. See {bpref "resolved-store-observation"}[the destination model] and {bpref "job-output-to-store"}[the end-to-end obligation].

## nix-grpc-store
%%%
tag := "nix-grpc-store-deployment"
%%%

For flake builds from CI, keep `FARM` pointed at the farm’s `grpc://` address. With a matching nix-grpc-store plugin, `nix build --store "$FARM" --eval-store auto .#packages.x86_64-linux.default` evaluates locally and sends builds to the farm. Hydra’s Helm chart exposes no compatible Nix store endpoint. Hydra’s {ref "headless-admission-deployment"}[headless queue] consumes registered work. [Farm CI commands](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/docs/kubernetes.md#L413-L453)

The Linux flake packages `nix-with-grpc-store` and `nix-grpc-store-server` for the pinned Nix version. Use `hydra-web-grpc-store` or `hydra-realization-worker-grpc-store` where the gateway or worker itself opens a `grpc://` store. The `jobset-distribution` test uses two standalone servers. The [farm chart](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/docs/kubernetes.md#L8-L18) requires a separate niks3 release.

For {ref "warm-worker-deployment"}[worker staging], a niks3 binary cache URL can serve as `derivationCache` if it exposes the full derivation closure to stock Nix over HTTP(S) with the required trust settings. Publishing build outputs alone need not supply the derivation or its inputs. The {ref "warm-transfer-checks"}[transfer test] uses a signed HTTP cache. Neither test exercises the farm chart or niks3. [Farm cache and API addresses](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/docs/kubernetes.md#L32-L35)

If you already run niks3, use its HTTP(S) cache read URL for {ref "named-receipt-deployment"}[receiving named outputs] and provision the signing public key separately. Arrange for a trusted publisher to push the selected closures. In the {ref "scheduled-niks3-checks"}[scheduled example], the operator provisions an explicit delivery order for the first selected output after worker retention. The controller calls the publisher through `--deliver-named` for that output. The driver pushes the other three directly. In this setup neither the queue nor the web gateway uploads the outputs. The web page reports build results without certifying cache availability.

The `nix-grpc-store` service runs next to the Nix daemon that imports, realizes, and serves the closure. The pinned client validates static input and output requirements before delegating the build. It can report sibling outputs alongside the requested one. Hydra checks the reported paths and projects the selected name in its response. [Pinned farm client](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/src/client/build.cc#L636-L668)

The direct store offers a Nix worker-protocol tunnel and separate RPCs for path queries, bulk imports, and NAR downloads. Several RPCs carry Nix worker-protocol records in protobuf envelopes. The farm places ready derivations on compatible workers through scheduling and build RPCs. The client rejects nested derived paths and requires statically known input and output paths, which excludes floating content-addressed outputs. The server checks for statically known output paths before admitting a build. [Wire records](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/proto/nix_remote.proto#L23-L72) [Store RPCs](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/proto/nix_remote.proto#L122-L146) [Scheduling RPCs](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/proto/nix_remote.proto#L275-L278) [Static farm paths](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/src/client/build.cc#L651-L668) [Nested derived paths](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/src/client/build.cc#L740-L746) [Worker admission](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/src/daemon/main.cc#L594-L606)

The farm rebuilds placements from reconnecting workers after scheduler loss. If the scheduler places the same derivation twice, it can revoke the newer placement when the original worker reconnects. An assignment or a cached verdict needs separate evidence for Hydra's request history and destination. Concurrent realizations of an input-addressed path may produce different bytes, so attribution follows the accepted artifact in the destination observation. [Farm restart](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/docs/farm.md#L29-L63) [Superseded placement](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/src/daemon/dispatcher.cc#L303-L321)

The import registers paths individually before optional cache publication. An interruption after registration begins can leave a valid subset of the closure. The server requires signature checks and disallows repair for imports from the write role. Realization uses temporary roots scoped to a daemon connection for its inputs and outputs through publication. An adapter must establish coherent usability in the named destination after failure and justify any promised lifetime. [Import and publication](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/src/daemon/main.cc#L372-L423) [Optional cache](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/src/daemon/cache.hh#L86-L102) [Scoped connection](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/src/daemon/main.cc#L156-L160) [Temporary roots](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/src/daemon/main.cc#L694-L701)

## nix-tarmac and iets

Tarmac plugs into Nix as a tarball fetch cache and as the persistent `tarmac://` evaluation store. The fetcher aims to preserve Nix's tree hash. The store's pack records derivations and sources, reports their Nix references, and lets external Nix copy them into the build store. Its upstream test checks that the derivation starts absent from that store and the subsequent build succeeds. Tarmac's cache has its own retention policy. The separate build store supplies the realization registry and observations of realized outputs. [Tarmac fetch cache](https://github.com/Mic92/nix-tarmac/blob/c1ab570b5925b1bf6b682e508d5e649e9ffceff1/README.md#L7-L17) [Evaluation store and retention](https://github.com/Mic92/nix-tarmac/blob/c1ab570b5925b1bf6b682e508d5e649e9ffceff1/README.md#L54-L97) [Derivation references](https://github.com/Mic92/nix-tarmac/blob/c1ab570b5925b1bf6b682e508d5e649e9ffceff1/plugin/store.cc#L322-L353) [Realization operations](https://github.com/Mic92/nix-tarmac/blob/c1ab570b5925b1bf6b682e508d5e649e9ffceff1/plugin/store.cc#L515-L525) [Upstream fixture](https://github.com/Mic92/nix-tarmac/blob/c1ab570b5925b1bf6b682e508d5e649e9ffceff1/tests/e2e.sh#L80-L122)

`iets eval-jobs` supplies discovery and registers instantiated jobs through a Nix worker connection while evaluation continues. The pinned instantiator requires a worker-protocol store, such as its local daemon. Separately, `iets plumbing build` accepts an existing derivation with named outputs and has a native gRPC farm client. That path depends on a compatible farm server and an available input closure. Its adapter correspondence remains open. Tarmac's evaluation store is available through its Nix plugin. [Instantiation](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/jobs/instantiate.rs#L43-L81) [Evaluation store options](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/docs/reference/commands.md#L602-L609) [Existing derivations](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/docs/reference/plumbing.md#L198-L222) [gRPC build sequence](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/docs/reference/builders.md#L229-L282)

A focused check ran the pinned `iets plumbing build --no-build` client against the packaged gRPC store. It copied a three-path derivation closure with matching NAR bytes and hashes. Replaying the request uploaded nothing and the selected output remained unbuilt. The optional web integration uses the pinned Nix store client for staging and realization.

The {ref "iets-grpc-direct-check"}[two-guest build test] submits an existing derivation with `iets plumbing build --builder "$STORE" --out dev "$drv"`. Iets speaks gRPC directly to one standalone store server without the Nix plugin. Add `--fetch-to DIR` to unpack the selected output separately from the client store.

## Binary cache and reusable transfer code

Harmonia serves Nix store metadata and NAR reads over HTTP and can sign the metadata. It can supply a worker's read-side substitution or serve an already published output. A worker still needs an import and realization endpoint. Hydra's Rust `store-transfer` library handles NAR import and export through a daemon. The existing builder and queue runner call it under their own protocol. Exposing it to Lean independently would require a standalone service and a correspondence for its acceptance and failure behavior. [Harmonia cache](https://github.com/nix-community/harmonia/blob/2c3ebef1db50e1c28e90d0bf463718a87ad4a616/README.md) [Hydra transfer library](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/crates/store-transfer/src/lib.rs)

The local two-store scenario starts with an evaluator's daemon store and a separate build store in the same Nix namespace. It stages the derivation closure, builds one named output in the target, and checks the target closure while evaluation remains open. The candidate comparison is based on pinned source. Vendor conformance tests still need to exercise a missing transitive reference, interrupted or asynchronous transfer, mismatched signature policy, and a selected output unknown until realization. A candidate can handle an unsupported realization by returning an explicit refusal or using a compatible worker as allowed by the request.

# Hosted and on-premises examples

An initial replicated deployment can use interchangeable gateways behind health-checked ingress, an existing highly available authority, and independent evaluator and realization services. Periodic reconciliation against that authority can recover outstanding work directly. The following service choices implement individual parts of this deployment.

* *Ingress and service replication.* AWS Application Load Balancer can route HTTP and gRPC with distinct target groups. An ECS service can maintain replicas across availability zones. A Kubernetes deployment can use Gateway API with Envoy Gateway for HTTP and gRPC, and bare-metal ingress needs a redundant address or load balancer. Preserve worker authority and route outstanding commands to their owner. A listener sharing the ledger can still have a stale observation. [AWS ALB target groups](https://docs.aws.amazon.com/elasticloadbalancing/latest/application/load-balancer-target-groups.html) [ECS services](https://docs.aws.amazon.com/AmazonECS/latest/developerguide/ecs_service-options.html) [Envoy Gateway gRPC](https://gateway.envoyproxy.io/docs/tasks/traffic/grpc-routing/)
* *History and failover.* RDS PostgreSQL Multi-AZ, Patroni, and CloudNativePG can manage writer promotion outside Hydra. Connect to the provider's writer endpoint and recover exact receipts after connection loss. Select replication and fencing that preserve the required history, including effects already exposed to readers. An asynchronous standby may omit acknowledged history. Provider failover still needs the lost-reply and stale-writer {bpref "database-failover-refinement"}[correspondence tests]. DynamoDB conditional transactions are a candidate for a distinct authority adapter. [RDS Multi-AZ failover](https://docs.aws.amazon.com/AmazonRDS/latest/UserGuide/multi-az-db-clusters-concepts-failover.html) [Patroni replication modes](https://patroni.readthedocs.io/en/latest/replication_modes.html) [CloudNativePG failover](https://cloudnative-pg.io/docs/current/failover/) [DynamoDB transactions](https://docs.aws.amazon.com/amazondynamodb/latest/developerguide/transaction-apis.html)
* *Wake-ups.* Standard SQS, NATS JetStream, and RabbitMQ quorum queues can prompt reconciliation. A message identifies what to re-read. Durable state or an outbox committed with the decision supplies the recoverable inventory. Duplicate delivery, an expired visibility lease, and lost acknowledgment each permit another reconciliation. Capacity release still requires settlement of the exact execution. A Lambda consumer can run a short idempotent reconciliation through the same roles. [SQS event delivery](https://docs.aws.amazon.com/lambda/latest/dg/with-sqs.html) [JetStream consumers](https://docs.nats.io/nats-concepts/jetstream/consumers) [RabbitMQ quorum queues](https://www.rabbitmq.com/docs/quorum-queues)
* *Workflow supervision.* Step Functions Standard can wait for an external job or an identified callback. Self-hosted Temporal can persist timers, workflow history, and activity retries. Either can supervise selected operations such as initiating an evaluation or retrying publication. Their adapters retain and resend the original Hydra operation identity. A workflow timeout can end the workflow's wait while a Nix process remains active. [Step Functions integration patterns](https://docs.aws.amazon.com/step-functions/latest/dg/connect-to-resource.html) [Self-hosted Temporal](https://docs.temporal.io/self-hosted-guide) [Temporal activity idempotency](https://docs.temporal.io/activity-definition#idempotency)
* *Compute and artifacts.* EC2 or an on-premises worker pool can supply the Nix daemon, store, and process boundary. AWS Batch and Kubernetes Jobs can supply worker lifecycle management when an adapter establishes the required launch and retirement evidence. S3 or an on-premises Nix binary cache can hold derivation and output closures, subject to the destination's acceptance and retention contract. The {ref "verification"}[stock Nix distribution fixture] exercises signed HTTP staging on separate hosts. [AWS Batch compute environments](https://docs.aws.amazon.com/batch/latest/userguide/create-compute-environment.html) [Kubernetes Jobs](https://kubernetes.io/docs/concepts/workloads/controllers/job/)

For Rust integration code, Tonic implements gRPC clients and servers, `kube` provides a Kubernetes client and controller runtime, and `async-nats` exposes JetStream. Temporal's Rust SDK supplies workflow and activity workers. These libraries connect to services that own their distributed state. Hydra's Lean roles continue to interpret reports, validate placements, and reconcile exact grants and results. [Tonic](https://github.com/grpc/grpc-rust) [kube](https://kube.rs/) [async-nats](https://docs.rs/async-nats/latest/async_nats/jetstream/) [Temporal Rust SDK](https://docs.temporal.io/develop/rust)

## Integration test backends

The NixOS test driver runs QEMU guests defined by `nodes` and systemd-nspawn containers defined by `containers`. On Linux, the QEMU fixtures use KVM. Separate guest kernels make a powered-off listener, a crashed data writer, and the Kubernetes container runtime and networking part of the tested failure domain. The ingress fixtures exercise receipt recovery through a stable address while the authoritative history remains available.

An all-container HAProxy run also exercised the application exchange and listener process loss. That fixture used distinct unit names for its listeners. The container backend shares the host kernel and needs a builder with `uid-range` support. It is a faster option for proxy and service-level checks where the host kernel and namespace isolation are outside the claim. The startup and failover of real Kubernetes pods and the whole-guest outage checks use QEMU. [Pinned NixOS test driver manual](https://github.com/NixOS/nixpkgs/blob/c8885d2a398f53541d10ffc942829889bb43c941/nixos/doc/manual/development/writing-nixos-tests.section.md#test-machines-ssec-nixos-test-machines)
