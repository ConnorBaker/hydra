import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"
set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Web UI and Lean control plane" =>
%%%
tag := "lean-web-deployment"
%%%

The deployment goal is a configurable `nix run` app that starts the site and Lean control plane together. Operators configure jobsets, evaluators, workers, artifact destinations, and persistence. Evaluation and realization can run on separate hosts. A scheduler uses current worker capability and accepted discovery evidence, so eligible builds can start while evaluation continues. See {bpref "report-materialization-contract"}[report registration], {bpref "scoped-grant-admission-loop"}[grant admission], and {ref "candidate-nix-backends"}[store and evaluator comparisons].

The web layer submits jobset commands and reads evaluation, queue, and result observations through a service interface. A user can follow an attributed job report through admission to its outcome. Successful evaluation, successful realization, and availability at a destination are distinct observations. See {bpref "job-membership"}[membership], {bpref "recover-committed-completion"}[completion], and {bpref "resolved-store-observation"}[store observation].

For a bundled deployment use the {ref "local-hydra-deployment"}[supervisor]. Check {ref "host-capability-deployment"}[host requirements] before choosing a managed execution mode. For a standalone gateway, start with the jobset file below.

# Running the web app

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

# Running separate services locally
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

## Comparing two evaluators locally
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

## Comparing both evaluators through the queue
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

## Trying two evaluator services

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

## Running the named queue under the supervisor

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

## Supervising the planner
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

# Host capabilities
%%%
tag := "host-capability-deployment"
%%%

Scheduling, report delivery, and worker sessions use exact operations and evidence supplied by their interfaces. A deployment's execution boundary must establish which physical occurrence it controls, prevent another launch for that occurrence, and account for all its work before releasing a hold. The {bpref "worker-replacement-settlement"}[settlement law] states those requirements independently of the host and process manager.

On Linux and Apple Silicon Darwin, `nix run .#hydra-web -- ./gateway.json` can run the gateway and Perl site with a direct Nix store route. A bundle can also supervise a direct evaluator with `managedIets` omitted from its config. On Darwin, select a direct store route or a remote realization worker with settlement support when the deployment needs reusable worker capacity.

The Linux managed build and evaluation adapters use systemd and cgroup v2 to observe their configured process scopes. The optional {bpref "evaluator-cgroup-usage"}[cgroup meter] measures one identified execution. An alternative executor must supply the same retirement evidence at its own boundary, including for work delegated outside the first process. Service shutdown and a root process's exit each supply weaker observations. Measurements that the host cannot provide remain unavailable.

Native worker and evaluator gRPC carry Hydra's control and report messages. A `grpc://` Nix store additionally needs a compatible Nix store plugin at the points that use that store selector. The `hydra`, `hydra-web`, `hydra-evaluator-worker`, and `hydra-realization-worker` app and package attributes evaluate for `aarch64-darwin`. Runtime verification currently covers Linux.

# Scheduling and service boundaries

The web gateway accepts jobset commands and exposes evaluation and realization observations. The process-local store route can ask an external planner for advice before it charges an eligible worker's local call slot. Native durable dispatch binds work to its configured worker profile and uses the retained assignment. Updating a placement policy leaves an already granted dispatch bound to its original worker.

The {bpref "placement-snapshot-interface"}[placement interface] supports multiple resources, including machine-local and shared limits. The headless queue can share one unit-slot pool or check and charge {bpref "headless-named-capacity-admission"}[overlapping named limits] for its enrolled evaluations and realizations in one SQLite transaction. The standalone `Plan` RPC computes advice from a snapshot. The queue reads durable demand, recovers prior receipts, and submits grants against current authority. Worker execution and settlement consume those grants through separate interfaces. For {ref "worker-locality-deployment"}[worker locality], the queue asks each selected request’s eligible workers for missing input sizes. The inline or remote planner receives the costs. The worker queries its store. A {ref "warm-worker-deployment"}[warm pool] uses a separate process to control replicas.

A local deployment can put the browser frontend, gateway, evaluator, realization worker, and planner in separate processes. The native evaluator and worker endpoints already work over loopback. Preserve the journal identity and every outstanding assignment when changing a listener address. Only start a standalone planner for a controller configured to use it. The {ref "lean-web-deployment"}[current web app] starts the frontend and gateway, and the worker apps can be started independently.

# Lean gRPC endpoints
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
