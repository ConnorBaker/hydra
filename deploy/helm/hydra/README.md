# Hydra on Kubernetes

## Example setups

[Render the examples locally](#try-the-chart) to inspect the resources.
The [values files](examples/) contain placeholders. Choose one deployment
path for a disposable test cluster.

| Path | Releases | Where the work runs |
| --- | --- | --- |
| [Browser and backend](#prepare-the-browser-and-backend-releases) | Install `hydra-backend` first, then `hydra-web` | Kubernetes runs the evaluator and gateways. Services route builds to host-managed workers. |
| [Reusable workers](#scale-reusable-realization-workers) | Install `hydra-workers` separately | Kubernetes runs the workers. The scheduler and scaler on the ledger host control admission and replica counts. |

The chart defaults to no roles. Pick at least one. Resource names are
fixed, so install each role only once per namespace. The chart installs
no HorizontalPodAutoscaler. The [K3s checks](#check-the-setups-on-k3s)
supply the images, paths and profiles for each scenario.

## Try the chart

Run from the checkout root. Set up a temporary directory in each shell
before using Nix. Rendering with Nix needs neither Helm nor a cluster.

```sh
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
examples=$(nix build --no-link --print-out-paths .#hydra-helm-examples)
ls "$examples"
cat "$examples/web-concurrent.yaml"
```

The output contains `backend.yaml`, `web.yaml`, `web-concurrent.yaml` and
`workers.yaml`. The two web manifests are alternatives for one release.
For installation, customize the input values linked below.

With Helm available, render individual profiles from your checkout.

```sh
chart=deploy/helm/hydra
helm template hydra-backend "$chart" -n hydra -f "$chart/examples/backend.yaml"
helm template hydra-web "$chart" -n hydra -f "$chart/examples/web.yaml"
helm template hydra-web "$chart" -n hydra -f "$chart/examples/web.yaml" --set web.concurrent=true
helm template hydra-workers "$chart" -n hydra -f "$chart/examples/workers.yaml"
```

## Prepare the browser and backend releases

You need Helm, kubectl and a cluster with the `hydra` namespace.
Preload the images on the selected hosts for `imagePullPolicy: Never`.

Before installing the web release, provision Gateway API resources,
Envoy Gateway, a CloudNativePG cluster and writer Service. The Secret
named by `web.databaseSecret` must contain `username` and `password`.
Keep credentials out of values files.

### Install the fixed backend

Save a customized copy of [backend.yaml](examples/backend.yaml) as
`backend.yaml` in the checkout root.

1. Set the evaluator hostname. Match `evaluator.state` to the journal
   directory in the image’s `/etc/hydra/evaluator.json`. Prepare that
   directory, its `tmp` subdirectory and the fixture gates. The evaluator
   uses the host Nix store and daemon socket.
2. Start the managed systemd workers on their assigned hosts. Each
   builder entry advertises one IPv4 address through a selectorless
   Service and an EndpointSlice. The slice declares readiness. Check
   each worker separately.

```sh
chart=deploy/helm/hydra
helm install hydra-backend "$chart" -n hydra -f backend.yaml
kubectl -n hydra get services
```

The evaluator requests one replica on one host. A rolling update can
overlap Pods. The tests cover fresh installs and recovery on the original
journal disk. Upgrades, fencing competing producers and recovery after
losing that disk remain open.

### Connect the gateways

Save a customized copy of [web.yaml](examples/web.yaml) as `web.yaml` in
the checkout root. Use the ClusterIPs printed above for
`web.evaluator.host` and each lane’s `worker.host`. Match ports, profiles
and worker identities. Each lane binds one jobset hostname to a database,
pool and worker. Set the Gateway, listener, writer Service and Secret names.

For concurrent service, add `--set web.concurrent=true` to the install.
The proxies log browser traffic in this mode. Use synthetic data.

```sh
chart=deploy/helm/hydra
helm install hydra-web "$chart" -n hydra -f web.yaml
kubectl -n hydra get deployments,httproutes
```

When separate registries share an evaluator journal, provision disjoint
invocation ranges before submitting work. Point each lane’s hostname at
the Gateway and check its jobset page for **Evaluate jobset**. With the
sample hostnames, public port and project, open
`http://first.hydra.test:30082/jobset/cluster/first` and
`http://second.hydra.test:30082/jobset/cluster/second`.

By default only the primary starts. The test driver explicitly scales
the Deployments and switches Service selectors for failover. In concurrent
mode both hosts serve the same routes.

## Scale reusable realization workers

Start with [workers.yaml](examples/workers.yaml). Each direct worker gets
a ConfigMap, a Recreate Deployment and a stable gRPC Service. The separate
`builders` list advertises host-managed endpoints.

Follow the [deployment walkthrough](../../../docs/manual/HydraDocs/Deployment.lean)
under **Autoscaling direct realization workers** for the queue, authority
listeners, Helm install and `pool.json`. Keep admission paused during setup.

### Prepare the pool

The scaler requests zero or one Pod per claimant. Add a standby to the
chart, the scaler roster and the queue’s eligible placements. Configure
queue capacity and host build limits separately.

Build the x86-64 Linux image from the checkout.

```sh
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
archive=$(nix build --no-link --print-out-paths .#hydra-realization-worker-image)
tar -xOzf "$archive" manifest.json | jq -er '.[0].RepoTags[0]'
```

For the default `imagePullPolicy: Never`, preload the image on each
selected node. For a registry, set each worker’s `image` to a published
tag and `imagePullPolicy` to `IfNotPresent` or `Always`. Configure pull
access separately.

Initialize the queue ledger. Replace the example nodes, authority
addresses and pins. Give each claimant a distinct protected listener on
the ledger host.

### Check trust and identity before installing

The chart requires an explicit boolean on every worker route.

Enable a direct success setting only if a successful return establishes
that **all** charged work has stopped, including descendants and delegated
builds. With both settings false, a successful attempt can stay charged.
A full pool can block new grants, and a charged worker cannot scale down.

| Route | Setting | Test profile | Walkthrough |
| --- | --- | --- | --- |
| Worker | `workers[].config.namedAuthority.trustDirectSuccess` | `true` in `workers.yaml` | Explicitly `false` |
| Evaluator | `evaluators[].trustDirectSuccess` in `routed.json` | `true` in `kubernetes-warm-jobset` | Defaults to `false` |

Set `workers[].config.namedAuthority.warmPool: true` for each worker and
`warmPool: true` separately on its authority. The Downward API supplies
`HYDRA_WORKER_INSTANCE` from `metadata.uid`. Protect this value and
authenticate transport. A new binding rejects claims from the old Pod UID.
It cannot cancel an earlier permission or distinguish container restarts.

### Supply build inputs

The image runtime uses `/nix/store`. Each trusted Pod can invoke the host
daemon and reads its store at `/host/nix/store`. Set the admission rule’s
`originStore` and each placement’s `targetStore` to `daemon?real=/host/nix/store`
to match the worker scope. Keep `storeDir` at `/nix/store`.

Provision the derivation closure on every eligible host or configure
on-demand staging. A grant alone cannot supply missing inputs.

For on-demand staging, set `workers[].config.launchScopes[].derivationCache`
to a stock HTTP(S) binary cache. Use a simple URL without credentials,
query or fragment.

Set `workers[].trustedPublicKeys` for the cache and existing dependencies.
The keys apply to every scope of the Pod client. Configure daemon trust
on each node separately. Keep signature checks enabled and signing secrets
out of values. Nix can accept content-addressed paths without signatures.

The worker verifies the advertisement and local contents before claiming
permission. A retry or refusal can leave inputs on disk.

### Compare worker stores

Skip this step to leave worker probes disabled. To compare placements
by missing inputs, configure a cache on every launch scope.

1. Set `workers[].config.footprintScope` to identify the node’s daemon
   store. Rotate it on store replacement or restore. A replacement Pod on
   the same store can keep it.
2. Repeat that identifier on the matching queue eligibility route and
   enable `workerLocality`. If a required worker cannot answer, the
   scheduler keeps its original plan.
3. Keep the default `perOffer` for one slot per worker. For multi-slot
   workers, see [per-store accounting](../../../docs/manual/HydraDocs/Deployment.lean)
   before changing the queue.

### Install and bind the workers

Grant the scaler `get` and `patch` on its Deployments and `list` on Pods
and `replicasets.apps` in its namespace. Protect Service selectors and
worker labels. Reserve `hydra.io/scale-revision` and `hydra.io/activation`
for the scaler.

A transition from zero requires an observed drain and changes the Pod
template. A replacement Pod in the same rollout can carry the same marker.
Fence earlier connections and outstanding deletions before allowing new
launches.

Start the authority listeners, then install the worker release.
Use the installed Deployment UIDs, ledger pins and worker roster to
prepare `pool.json` as in the walkthrough. Helm’s `warm` controls only
the initial replica count.

### Start the scaler

Run one continuous scaler from the checkout on the ledger host. It
maintains the baseline and wakes workers for held grants. To let B poll
while A waits on a Deployment read, set `"parallelism": 2` in `pool.json`
before starting. It defaults to one.

```sh
nix run .#hydra-scheduler -- warm-pool ./pool.json
```

With the original baseline settings, wait for `activated` or `running`
for claimant `"19"` and `cold` for `"20"` before admitting work.

Use `--inspect` to compare enrolled gates with observed Pods on the
ledger host. Even a failed `--once` can supersede the running scaler.

```sh
nix run .#hydra-scheduler -- warm-pool ./pool.json --inspect
```

### Prewarm a standby under load

The optional `pressure` setting in `pool.json` needs a charged source and
a fresh CPU reading from its dedicated allocation. Pod counters miss builds
delegated to the host daemon.

Supervise `hydra-phase-collect --serve-baseline` on the dedicated daemon
host and `hydra-phase-collect --relay-baseline` on the ledger host. The
chart deploys neither. See **Delivering readings automatically** in the
walkthrough to protect the gRPC route, pin the meter and give the relay
exclusive ownership of the sample file.

### Replace or stop a scaler

Keep the scaler as the only replica writer. Use SQLite directly and
preserve the ledger and enrollment counter. Stop the old scaler before
replacement. Drain or fence all SQLite children before upgrading from
a version without enrollment checks.

Before changing or removing the release, drain the pool and stop the
scaler. Fence workers using older `daemon` bindings. Upgrade the ledger
offline with older writers fenced. Use matching worker, authority and
scaler versions. Mixed rollouts are unsupported.

## Check the setups on K3s

The Linux `helm-chart` check renders the examples offline. For the
[NixOS tests](../../../nixos-tests/default.nix), use x86-64 Linux with
KVM. Run each separately. Allow room for images and the host in addition
to guest memory.

| Test | What to check | Guest memory |
| --- | --- | --- |
| `kubernetes-hydra` | Browser submission and writer failure with both releases | 16 GiB |
| `kubernetes-concurrent-gateways` | Both web replicas serve the same routes | 16 GiB |
| `kubernetes-warm-pool` | Grant-driven scaling, reuse and Pod replacement | 8 GiB |
| `kubernetes-warm-pressure` | CPU pressure prepares a standby before its grant | 8 GiB |
| `kubernetes-warm-jobset` | Two host evaluators instantiate the same derivation. A grant wakes the second worker. Helm deploys only the workers. | 10 GiB |

Choose a test from the table and set `scenario` to its name.

```sh
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
scenario=kubernetes-hydra
nix build -L --no-link ".#hydraJobs.nixosTests.$scenario.x86_64-linux"
```

See [Verification](../../../docs/manual/HydraDocs/Verification.lean)
for the full scenarios and remaining checks.
