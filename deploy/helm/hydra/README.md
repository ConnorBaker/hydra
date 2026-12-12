# Hydra on Kubernetes

## Example setups

[Render the examples locally](#try-the-chart) before choosing a setup. The values files contain placeholders. The [NixOS tests](../../../nixos-tests/default.nix) supply matching images, paths and profiles on offline K3s guests.

| Setup and values | Helm creates | You provide | NixOS test |
| --- | --- | --- | --- |
| Fixed backend · [backend.yaml](examples/backend.yaml) | Evaluator Deployment and Service, plus Services and EndpointSlices for host builders | Evaluator state, host Nix daemon and managed builders | `kubernetes-hydra` |
| Web gateways · [web.yaml](examples/web.yaml) | Primary and replacement web Deployments, a ConfigMap, Services and HTTPRoutes | Backend addresses, Envoy Gateway, CloudNativePG writer and Secret | `kubernetes-hydra`, or `kubernetes-concurrent-gateways` with `web.concurrent=true` |
| Reusable workers · [workers.yaml](examples/workers.yaml) | ConfigMap, Deployment and Service per direct worker | Host Nix daemons, named ledger, authority listeners, scaler and optional pressure feed | `kubernetes-warm-pool`, `kubernetes-warm-pressure` |

[Install the fixed backend before the web gateways](#prepare-the-browser-and-backend-releases) to obtain the Service addresses. [Reusable workers](#scale-reusable-realization-workers) use a separate release. In `kubernetes-warm-jobset`, Helm deploys only those workers. The test runs the browser UI, gateway, scheduler and evaluators on the hosts.

## Try the chart

From the repository root, use Nix to inspect the tested manifests without installing Helm or connecting to a cluster.

```sh
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
examples=$(nix build --no-link --print-out-paths .#hydra-helm-examples)
ls "$examples"
cat "$examples/web-concurrent.yaml"
```

The output contains `backend.yaml`, `web.yaml`, `web-concurrent.yaml` and `workers.yaml`. These are rendered resources with example settings. Edit the [values files](examples/) before installing. The two web manifests are alternatives for the same release.

With Helm available, render individual profiles from your checkout.

```sh
chart=deploy/helm/hydra
helm template hydra-backend "$chart" -n hydra -f "$chart/examples/backend.yaml"
helm template hydra-web "$chart" -n hydra -f "$chart/examples/web.yaml"
helm template hydra-web "$chart" -n hydra -f "$chart/examples/web.yaml" --set web.concurrent=true
helm template hydra-workers "$chart" -n hydra -f "$chart/examples/workers.yaml"
```

The Linux `helm-chart` check builds the same examples. To exercise the integrated browser and writer failure scenario on x86-64 Linux with KVM, allow 16 GiB of guest memory plus space for the host and images.

```sh
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-hydra.x86_64-linux
```

By default `evaluator.enabled` and `web.enabled` are false and both `builders` and `workers` are empty. Select at least one role. Names are fixed. Install each role once per namespace.

## Prepare the browser and backend releases

Use a disposable test cluster with the `hydra` namespace. Preload images on the selected hosts for `imagePullPolicy: Never`. Prepare Gateway API resources, Envoy Gateway, the CloudNativePG cluster, writer Service and application Secret separately. The Secret named by `web.databaseSecret` must have `username` and `password` keys. Keep credentials out of values files.

Adapt `examples/backend.yaml` as `backend.yaml`. Set the evaluator hostname and match `evaluator.state` to the journal directory in the image’s `/etc/hydra/evaluator.json`. Prepare that directory, its `tmp` subdirectory and the fixture gates. The evaluator uses the host Nix store and can call the daemon through its mounted socket. Start managed systemd workers on their assigned hosts. Each builder entry advertises one IPv4 address through a selectorless Service and an EndpointSlice. The slice declares readiness. Check each worker separately.

```sh
helm install hydra-backend "$chart" -n hydra -f backend.yaml
kubectl -n hydra get services
```

Adapt `examples/web.yaml` as `web.yaml`. Set `web.evaluator.host` and each lane’s `worker.host` to the corresponding ClusterIPs. Match ports, profiles and worker identities. Each lane binds one jobset hostname to a database, pool and worker. Set the existing Gateway, listener, writer Service and Secret names.

```sh
helm install hydra-web "$chart" -n hydra -f web.yaml
kubectl -n hydra get deployments,httproutes
```

Provision disjoint invocation ranges before submitting work when separate registries share an evaluator journal. Check each route through its public hostname and port.

The web example starts the primary and leaves the replacement at zero replicas. The driver explicitly scales the Deployments and switches Service selectors. With `web.concurrent=true`, both hosts serve the same routes and the proxies log browser traffic for the test. Use synthetic data. Neither mode installs a HorizontalPodAutoscaler.

The evaluator requests one replica on one host. A rolling update can overlap Pods. The tests cover fresh installs and recovery on the original journal disk. Upgrades, fencing competing producers and recovery after losing that disk remain open.

## Scale reusable realization workers

The `workers` profile uses Recreate Deployments and leaves the existing `builders` endpoints under host management. Run the three-guest tests separately from the repository root.

```sh
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-warm-pool.x86_64-linux
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-warm-pressure.x86_64-linux
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-warm-jobset.x86_64-linux
```

### Prepare the pool

The scaler requests zero or one Pod per configured claimant. To run jobs on an additional standby, include the worker in the chart, scaler roster and eligible queue placements. See [Autoscaling direct realization workers](../../../docs/manual/HydraDocs/Deployment.lean) for the separate controls on placement, queue capacity and host builds.

Build the x86-64 Linux image from the checkout.

```sh
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
archive=$(nix build --no-link --print-out-paths .#hydra-realization-worker-image)
tar -xOzf "$archive" manifest.json | jq -er '.[0].RepoTags[0]'
```

Preload the exact image on each selected node for the default `imagePullPolicy: Never`. For a registry, set each worker's `image` to a published tag and `imagePullPolicy` to `IfNotPresent` or `Always`. Configure pull access separately. Initialize the queue ledger. Replace the example nodes, authority addresses and pins. Each claimant needs a distinct protected listener on the ledger host.

**Check both trust settings before installation.** The chart requires an explicit boolean for `workers[].config.namedAuthority.trustDirectSuccess`. The test profile `examples/workers.yaml` sets it to `true` for both workers. The walkthrough overrides both to `false`. Direct evaluators have a separate `evaluators[].trustDirectSuccess` in the scheduler’s `routed.json`. The `kubernetes-warm-jobset` test enables it. The walkthrough leaves it at the default `false`.

Enable either only if success on that route establishes that all work charged to the attempt has stopped, including descendants and delegated builds. With both settings false, successful attempts can remain charged. A full pool can block new grants, and a charged worker cannot scale down.

Set `workers[].config.namedAuthority.warmPool: true` for every worker and `warmPool: true` separately for its authority. The Downward API supplies `HYDRA_WORKER_INSTANCE` from `metadata.uid`. Protect this value and authenticate transport. A new binding rejects claims presenting the previous Pod UID. It cannot cancel an earlier permission or distinguish container restarts. Upgrade the ledger offline with all older writers fenced. Use matching worker, authority and scaler versions. Mixed rollouts are unsupported.

Chart 0.5.0 keeps the image runtime at `/nix/store`. Each trusted Pod can invoke the host daemon and reads the host store at `/host/nix/store`. Set the admission rule's `originStore` and each placement's `targetStore` to `daemon?real=/host/nix/store`, matching the worker scope. Keep `storeDir` at `/nix/store`. Provision each eligible host with the derivation closure or configure on-demand staging. In the [jobset form test](../../../docs/manual/HydraDocs/Verification.lean), a host evaluator on each agent instantiates the same derivation. The second worker starts from zero replicas on a grant. The chart deploys only the workers for this test. Drain and fence workers using older `daemon` bindings before migrating.

For on-demand staging, set `workers[].config.launchScopes[].derivationCache` to a stock HTTP(S) binary cache. Use a simple URL without credentials, query or fragment. Set `workers[].trustedPublicKeys` to the Nix public keys needed for the cache and existing dependencies. These keys apply to all scopes of that Pod client. Configure each node daemon’s trust separately. Protect the cache, keep signature checks enabled and never include a signing secret in values. Nix can accept content-addressed paths without a signature.

The worker verifies the advertisement and the local contents before asking for launch permission. A retry or a subsequent refusal can leave inputs on disk.

For optional placement by missing inputs, configure a cache on every launch scope and set `workers[].config.footprintScope` to identify that node’s daemon store. Use the same identifier on its queue eligibility route and enable `workerLocality`. Rotate the identifier on store replacement or restore. A replacement Pod on the same store can keep it. If any required worker is offline and cannot answer, the scheduler keeps its original plan. Omit the identifier to disable the worker probe. Keep the default `perOffer` for one slot per worker. For multi-slot workers, see [per-store accounting](../../../docs/manual/HydraDocs/Deployment.lean) before changing the queue.

Give the scaler `get` and `patch` on its Deployments and `list` on Pods and `replicasets.apps` in its namespace. Protect Service selectors and worker labels. Leave `hydra.io/scale-revision` and `hydra.io/activation` to the scaler. A transition from zero requires an observed drain and changes the Pod template. A replacement Pod in the same rollout can carry the same marker. Fence earlier connections and outstanding deletions before allowing new launches.

### Start the scaler

Keep admission paused. Start the authority listeners and install the worker release. Use the installed Deployment UIDs, ledger pins and worker roster to prepare `pool.json` as in the walkthrough. Helm’s `warm` sets only the initial replica count. The scaler maintains the baseline and wakes workers for held grants.

Run one continuous scaler on the ledger host from the checkout. To let B poll while A waits on a Deployment read, set `"parallelism": 2` in `pool.json` before starting. It defaults to one.

```sh
nix run .#hydra-scheduler -- warm-pool ./pool.json
```

With the original baseline settings, wait for `activated` or `running` for claimant `"19"` and `cold` for `"20"` before admitting work. On the ledger host, use `nix run .#hydra-scheduler -- warm-pool ./pool.json --inspect` to compare enrolled gates with observed Pods. See **Inspecting the warm pool** in the walkthrough. Even a failed `--once` can supersede the running scaler for those claimants.

The optional `pressure` setting in the scheduler’s `pool.json` can prepare a standby before its first grant. It needs a charge on a configured source and a fresh CPU reading from the dedicated allocation. The Pod’s counters do not capture builds delegated to the host daemon.

For automatic pressure readings, supervise `hydra-phase-collect --serve-baseline` on the dedicated daemon host and `hydra-phase-collect --relay-baseline` on the ledger host. The chart does not deploy them. Follow **Delivering readings automatically** in the walkthrough to protect the gRPC route, pin the meter and give the relay exclusive ownership of the sample file.

Give the scaler exclusive control of replica counts. Use SQLite directly and preserve the ledger and its enrollment counter. Stop the old scaler before replacement. Drain or fence all SQLite children before upgrading from a version without enrollment checks. Drain the pool and stop the scaler before changing or removing the release.
