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

The Perl site submits jobset triggers and displays gateway observations; `hydra-direct-gateway` / `hydra-web-gateway` bind requests and track {bpref "discovery-observation"}[selected outputs]; the scheduler admits {bpref "report-materialization-contract"}[reported work]; workers realize outputs and separate {bpref "recover-committed-completion"}[completion] from {bpref "publication-observation"}[destination availability].

# Running the web app

Restrict web and gateway listeners to authorized callers. Configure `jobsets.json` with locked `source`, `evaluationArgs`, and `selections`, then launch:

```
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix run .#hydra-web -- ./jobsets.json
```

Defaults: loopback ports `3000` (web) and `8089` (gateway), state in `HYDRA_WEB_STATE_DIR`, pinned Iets and Nix (`daemon` store). Optional `"localBuildLogs": true` exposes the last 64 KiB of local build logs on non-worker/non-remote stores.

* *Views.* *Projects*, *Queue*, *Queue summary*, *Run history*, *Search*, *Latest steps*, *Machine status*, *Queue Runner Status*, *Job history*, and *Compare runs* read gateway endpoints independently. Scheduled jobsets expose *Request restart as a new run* ({bpref "native-trigger-registry"}[linked restart]).
* *Triggers & shutdown.* Active local runs deduplicate triggers in memory; durable replay requires a registry. TERM/INT stops admission and terminates local evaluators or cancels remote reconciliation while remote work may continue.

# Reconcile without the web process
%%%
tag := "headless-reconciliation"
%%%

Set `"headlessReconciliation": true` inside `remote` before first use and run listener and reconciler separately:

```
nix run .#hydra-web -- ./gateway.json
nix run .#hydra-web -- --reconcile ./gateway.json
```

Share one SQLite path, fixed PostgreSQL service, or {ref "routed-realization-deployment"}[routed PostgreSQL authority] across listener, controllers, and worker. For planned admission on SQLite or fixed PostgreSQL, add `"plannedRealization": true` on every role and set `"realizationPlanner": {"host":"127.0.0.1","port":50080}` only on the controller copy running `--reconcile`.

# Running separate services locally
%%%
tag := "local-hydra-deployment"
%%%

Run `nix run .#hydra -- ./examples/local/deployment.json` (or `hydra-local-web`, `hydra-local-direct`). The supervisor starts configured evaluators, realization worker, planner, and scheduler processes under a locked private state directory, stopping the bundle on unexpected child exit. Use `hydra.lib.mkLocalHydra { inherit system; scheduler = true; ... }` to select bundled binaries.

## Schedule the greeting with HiGHS
%%%
tag := "local-scheduled-greeting"
%%%

`nix run .#hydra -- ./examples/local-scheduled/deployment.json` runs HiGHS (`50113`), evaluator (`50111`), worker (`50112`), site (`3011`), gateway (`8111`), and three scheduler loops for `local/hello`, enabling `readGrants`, `readCapacity`, `readProposals`, `readSchedulerRoster`, `readRouteHolds`, `readRouteChecks`, `retainObservations`, and `readRetainedObservations`. Add `namedPublication` under `remote` to display confirmed {ref "named-delivery-deployment"}[named delivery] observations.

## Comparing two evaluators locally
%%%
tag := "local-evaluator-comparison"
%%%

Build `.#hydra-evaluator-comparison` and run `nix run .#hydra -- ./examples/evaluator-comparison/deployment.json` to compare Iets (`compare/iets`) and `nix-eval-jobs` (`compare/nix-eval-jobs`) on identical inputs.

## Comparing both evaluators through the queue
%%%
tag := "local-scheduled-comparison"
%%%

Run `nix run .#hydra -- ./examples/evaluator-comparison/scheduled.json` to compare both providers through the named queue (ports `8091`, `50062`, `50072`). Initialize dual-evaluator routing with `nix run .#hydra-init-evaluator-comparison -- _out/dual-comparison`.

## Supervising the planner
%%%
tag := "local-planner-deployment"
%%%

Set `"planner": {"backend": "reference"|"highs", "host": "127.0.0.1", "port": 50080}` in `deployment.json` alongside matching `remotePlanner` or `realizationPlanner` endpoints.

# Running on two machines
%%%
tag := "two-host-deployment"
%%%

Initialize with `nix build .#hydra-init-two-hosts --out-link _out/two-host-tools` (see `examples/two-hosts/README.md` and `examples/nixos-fleet/README.md`): worker runs evaluator (`18060`) and builder (`18070`); controller runs web UI (`3003`) and launch authority (`18075`). Restrict cleartext gRPC to trusted peers.

# Host capabilities
%%%
tag := "host-capability-deployment"
%%%

Linux supports direct Nix, systemd/cgroup v2 managed execution, and optional meters. `aarch64-darwin` evaluates package sets (`nix eval --offline --impure --json --file scripts/check-platforms.nix`) and cross-compiles meter helpers; managed execution and cgroup supervision require remote Linux providers.

# Lean gRPC endpoints
%%%
tag := "lean-grpc-endpoints"
%%%

:::table +header
* * Protobuf service
  * Role / calls
* * `hydra.scheduler.v1.Scheduler`
  * `Plan` on bounded windows ({bpref "grpc-snapshot-planner"}[planner])
* * `hydra.scheduler.v1.SnapshotUpload`
  * `Begin`, `Append`, `Finish`, `Read`, `Release` (`--upload-bytes`)
* * `hydra.registry.v1.JobsetRunRegistry`
  * `Register`, `Lookup`, `Latest`, `Page`, `Inventory` ({bpref "native-trigger-registry"}[registry])
* * `hydra.adhoc.v1.BuildIngress`
  * `Submit`, `Observe` ({ref "local-build-ingress-deployment"}[build ingress])
* * `hydra.evaluator.v1.JobsetEvaluation`
  * `Start`, `StartAtAuthority`, `Prelaunch` ({bpref "managed-start-recovery"}[evaluation])
* * `hydra.evaluator.v1.ReportPages`
  * `ReadPage`, `ReadBlobChunk` and `*AtAuthority` variants ({bpref "grpc-evaluation-journal-page"}[pages])
* * `hydra.worker.v1.RealizationWorker`
  * `Control` (`BIND`, `START`, `OBSERVE`, `REVOKE`, `CONFIRM_QUIESCENCE`, `COMPLETE`, `SETTLE`)
* * `hydra.activities.v1.WorkerActivities`
  * `Read` ({bpref "headless-named-realization-consumer"}[activity read])
* * `hydra.authority.v1.WorkerRoute`
  * `Check` ({bpref "grpc-worker-control"}[route check])
* * `hydra.authority.v1.NamedAuthority` / `ManagedAuthority`
  * `Invoke` (`VERIFY`, `PERMISSION`, `CURRENT`, `CLAIM`, `CLAIM_AT`, `RETIRE`, `RESOLVE`, `RELEASE`)
* * `hydra.footprint.v1.WorkerFootprint`
  * `Observe`, `ObserveGroup` ({bpref "worker-locality-roster-execution"}[locality])
* * `hydra.delivery.v1.Receiver`
  * `Reconcile` (`PROBE`, `INSTALL`, `OBSERVE`)
* * `hydra.baseline.v1.Baseline`
  * `Latest` ({bpref "warm-pool-turns"}[baseline relay])
:::

# Build notice inboxes

Provision sender and subscriber inboxes with `hydra-web --provision-notifications PATH` (SQLite) or `--provision-postgres-notifications CONF SERVICE` (PostgreSQL). Configure `remote.notifications` with matching `sender`, `subscribers`, and identities; keep provider choices fixed across restarts.
