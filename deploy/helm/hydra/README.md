# Hydra on Kubernetes

For flake consumers, `hydra.lib.fleetHelm` contains `hydra/` (this chart) and `verify-workers.py`.

## Example setups

[Render the examples locally](#try-the-chart) to inspect the resources.
The [values files](examples/) are render examples with placeholder addresses, profiles and image paths.
For a runnable disposable cluster, [choose a K3s test](#check-the-setups-on-k3s).
The chart alone does not provision a production system.

| Path | Releases | Where the work runs |
| --- | --- | --- |
| [Browser and backend](#prepare-the-browser-and-backend-releases) | Install `hydra-backend` first, then `hydra-web` | Kubernetes runs the evaluator and gateways. Services route builds to host-managed workers. |
| [Shared evaluator](#share-one-postgresql-journal-between-two-evaluator-pods) | Install `hydra-shared` separately | Two evaluator Pods serve one protected PostgreSQL journal. |
| [Managed evaluator](#route-managed-evaluation-to-two-systemd-hosts) | Install `hydra-managed` separately | A stable Service routes to two managed evaluator hosts sharing one protected PostgreSQL journal. |
| [Reusable workers](#scale-reusable-realization-workers) | Install `hydra-workers` separately | Kubernetes runs the workers. The scheduler and scaler on the ledger host control admission and replica counts. |
| [Scheduled gateway](#serve-a-scheduled-managed-warm-jobset) | Install the host worker Service first, then the gateway | A gateway Pod accepts triggers. Separate host processes supervise evaluation and warm realization. |
| [Managed worker Pods](#bootstrap-managed-postgresql-worker-pods) | Render and create each worker once, then install the scaler | Each worker builds in its own local Nix store and claims through the managed PostgreSQL fleet. |

Enable at least one role.
Resource names are fixed, so install each role only once per namespace.
The chart installs no HorizontalPodAutoscaler.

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

The output contains `backend.yaml`, `evaluator-postgres.yaml`, `evaluator-managed.yaml`,
`web.yaml`, `web-concurrent.yaml`, `workers.yaml`, `managed-warm-workers.yaml`
and `managed-warm-publication.yaml`. The two web manifests are alternatives
for one release. The last two are alternative worker bootstrap records.
The `chart` output of the same derivation is the exact checked archive.
`services.k3s.charts.hydra = hydra.packages.${system}.hydra-helm-examples.chart;`
serves it on a NixOS K3s server without installing a release. For installation,
customize the input values linked below. Keep secrets out of Nix values.

With Helm available, render individual profiles from your checkout.

```sh
chart=deploy/helm/hydra
helm template hydra-backend "$chart" -n hydra -f "$chart/examples/backend.yaml"
helm template hydra-shared "$chart" -n hydra -f "$chart/examples/evaluator-postgres.yaml"
helm template hydra-managed "$chart" -n hydra -f "$chart/examples/evaluator-managed.yaml"
helm template hydra-web "$chart" -n hydra -f "$chart/examples/web.yaml"
helm template hydra-web "$chart" -n hydra -f "$chart/examples/web.yaml" --set web.concurrent=true
helm template hydra-workers "$chart" -n hydra -f "$chart/examples/workers.yaml"
```

### Share one PostgreSQL journal between two evaluator Pods

Use [evaluator-postgres.yaml](examples/evaluator-postgres.yaml) for a fresh
release in a namespace without another `hydra-evaluator`. This example runs
direct profiles. It omits builders and the systemd capture host. To keep an
existing SQLite history available, retain its original route and use a new
namespace and journal authority. A rolling update cannot migrate that history.

1. On every eligible node, prepare a trusted Nix daemon and root the same
   evaluator, psql, Iets and source closures in the host store. The Pod mounts
   that store over the image store and connects to the daemon socket. Arrange
   separate builder access to derivations and inputs. PostgreSQL stores the
   journal only. Preload the chosen image or set
   `evaluator.postgresJournal.imagePullPolicy` to `IfNotPresent` or `Always`.
2. [Provision the protected journal](../../../docs/manual/HydraDocs/Deployment/Evaluators.lean)
   once against a single writable history. Use `/etc/hydra/pg_service.conf`
   as `postgresJournal.serviceFile` even at provisioning. Create a protected,
   versioned Secret named by `evaluator.postgresJournal.secret` in the release
   namespace. Supply the two keys `pg_service.conf` and `evaluator.json`.
   The chart mounts them read-only at `/etc/hydra` with mode 0400 for a
   root process. Keep credentials out of Helm values. Set the returned
   `prelaunchAuthority`, service name, epoch, admission limit and identical
   profiles in the configuration. Omit `journal`, `sqlite`, `managedIets` and
   publication settings. The chart invokes `--serve-postgres` to reject SQLite.
3. Install with the customized values. Point protected clients at the
   `hydra-evaluator` Service using that same journal authority. Confirm both
   Pods are Ready on distinct hosts and verify a protected read on each.

```sh
helm install hydra-shared deploy/helm/hydra -n hydra -f evaluator-postgres.yaml
kubectl -n hydra rollout status deployment/hydra-evaluator
kubectl -n hydra get pods -l app=hydra-evaluator -o wide
```

Each Pod gets a private `emptyDir` at `/tmp` for `HOME` and `TMPDIR`.
No journal directory is mounted. Required hostname anti-affinity needs two
eligible hosts. Set `evaluator.postgresJournal.spreadZones: true` to prefer
different zones. Rollouts allow one unavailable Pod and zero surge.
Keep journal and profile bindings stable during overlap. Use a new Secret
name to roll out configuration changes. Fence old database primaries and
preserve acknowledged commits before advancing an epoch. gRPC readiness
alone cannot verify the current epoch. A lost producer may leave an open
attempt that still needs authorized recovery. The offline chart check
covers rendering and schema validation. Cluster failover remains untested.

### Route managed evaluation to two systemd hosts

[Evaluator-managed values](examples/evaluator-managed.yaml) install only a
selectorless IPv4 Service and its EndpointSlice. Use a fresh release and a
namespace without another `hydra-evaluator` or slices for that Service.
Keep [backend.yaml](examples/backend.yaml) for the original single local
evaluator. The PostgreSQL Pod example above runs direct profiles. Managed
Iets starts transient services on Linux systemd hosts with cgroup v2.

1. Prepare two trusted hosts with the same pinned `hydra-evaluator-worker`,
   Iets, daemon and source closures. Create a private persistent
   `/var/lib/hydra-evaluator/capture` on **each** host for local supervision.
   Only PostgreSQL holds the accepted journal. Configure a protected
   `[evaluator]` libpq service at `/etc/hydra/evaluator.conf` on both hosts,
   pointing to the same fenced writer and dedicated evaluator database.
   Give the detached capture services access too. Keep credentials out of
   Helm, the store and the gateway. Restrict h2c traffic to trusted callers.
2. Customize the [managed evaluator configuration](../../../examples/managed-warm-helm/evaluator-postgres.json)
   outside the checkout. For separate builder stores configure
   [signed publication before append](../../../docs/manual/HydraDocs/Deployment/Evaluators.lean)
   on **both** hosts for the selected outputs. Set `derivationPublication`
   and `publishBeforeAppend: true` together. Ensure builders can retrieve
   verified inputs from either producer. The sample alone omits cache export.
3. Follow [journal provisioning and grants](../../../docs/manual/HydraDocs/Deployment/Evaluators.lean).
   Run the first block once under exclusive custody in a protected directory.
   After a lost reply inspect the original writer before proceeding.

```sh
set -euC
umask 077
authority=$(hydra-evaluator-worker --provision-journal evaluator-postgres.json)
jq -e --arg id "$authority" '.prelaunchAuthority = $id' evaluator-postgres.json > evaluator.json
```

Distribute that identical `evaluator.json` to both hosts at
`/etc/hydra/evaluator.json`. Preserve the service name and absolute service
file path, epoch, admission limit and profile. Run under systemd on each
host with its own private IPv4 address and restricted database credentials.

```sh
hydra-evaluator-worker --serve-postgres /etc/hydra/evaluator.json "$host_ip:20060"
```

Install the route from the checkout with both hosts initially disabled.
Set `work` to the protected working directory. Replace the sample addresses
with two distinct routable host addresses outside the Service range.

```sh
chart=deploy/helm/hydra
cp "$chart/examples/evaluator-managed.yaml" "$work/route.yaml"
helm install hydra-managed "$chart" -n hydra -f "$work/route.yaml"
kubectl -n hydra get service hydra-evaluator -o jsonpath='{.spec.clusterIP}'
```

Verify the writer epoch, profile and a protected journal read against each
host directly. A health response alone is insufficient. Set `ready: true`
only for verified peers in `route.yaml`. Apply the complete pair after
every change.

```sh
helm upgrade hydra-managed "$chart" -n hydra -f "$work/route.yaml"
kubectl -n hydra get endpointslice hydra-evaluator-hosts -o yaml
```

For [managed warm setup](../../../examples/managed-warm-helm/README.md),
set `setup.json` fields `host` and `port` to the Service ClusterIP and
`20060` before installation. Set `rule.authority` to the original
`prelaunchAuthority`. Keep that Service and its address for both gateway
and reconciler. Both must reach the cluster network. Copy the profile’s
source and argument array into `site.json` under `source`. Managed Iets
adds `--eval-store daemon` itself. Set `iets` to the exact producer path.

The operator owns readiness. Disable a suspect peer and upgrade promptly.
The slice omits disabled peers, including both when neither qualifies.
Check propagation and fence old processes and writers independently.
Removing an endpoint cannot stop existing connections or authorize a
replacement for an abandoned Begin. Avoid rollback to stale ready flags.
This example leaves automatic health checks, replaceable managed evaluator
Pods, autoscaling and cluster failover unverified.

### Render two evaluators and two builders

Keep the backend release above. Add a second evaluator in its own namespace.
Clear the builder list so only the first release advertises the two workers.
In the web release, send the second jobset to the peer and leave the first on
the default evaluator. From the checkout root run these additional renders.

```sh
chart=deploy/helm/hydra
helm template hydra-peer "$chart" -n hydra-peer -f "$chart/examples/backend.yaml" \
  --set-json 'builders=[]' --set-string evaluator.hostname=kube4
helm template hydra-web "$chart" -n hydra -f "$chart/examples/web.yaml" \
  --set-string 'web.lanes[1].evaluatorRoute.host=10.43.0.20,web.lanes[1].evaluatorRoute.authority=peer-evaluator' \
  --set 'web.lanes[1].evaluatorRoute.port=50060'
```

Check that `hydra-peer` contains only a Deployment and a Service, both named
`hydra-evaluator`. In the `hydra-web` ConfigMap compare `remote.evaluator`
in `first.json` and `second.json`. They should point to `10.43.0.10` and
`10.43.0.20` respectively. Each keeps its own realization worker and database.
These addresses are placeholders.

## Prepare the browser and backend releases

The [browser test](../../../nixos-tests/kubernetes-hydra.py) supplies the dependencies below outside Helm.
For your own test cluster, use Helm and kubectl with the `hydra` namespace.
Block submissions until both registries have distinct invocation ranges.

### Prepare the hosts and databases

1. Install the Gateway API resources, Envoy Gateway and a Gateway with the configured listener.
   Provision CloudNativePG, its writer Service and one database per lane (`hydra_a` and `hydra_b` in the example).
   Give the web application access to both databases through the Secret named by `web.databaseSecret` with keys `username` and `password`.
   Provision a private libpq service file for each host worker to reach its own lane’s database.
   Keep credentials out of Helm values.
2. Preload the [evaluator](../../../nixos-tests/kubernetes/evaluator.nix) and [web](../../../nixos-tests/kubernetes-hydra-web.nix) images on their respective nodes for `imagePullPolicy: Never`.
   Match executable paths to the images.
   On the evaluator host, prepare the journal directory and its `tmp` subdirectory.
   The Pod mounts the host daemon socket, journal directory and Nix store.
   The mount hides the image’s `/nix/store`.
   Keep the evaluator, configuration target, source and dependencies rooted in the host store as in the evaluator fixture’s `node.virtualisation.additionalPaths`.
   The test driver pauses and resumes work through named pipes.
   For independent runs use jobs and workers without those gates.
3. [Prepare each managed builder](../../../nixos-tests/kubernetes/managed-builder.py) with the selected derivation closure in its local store.
   Match the worker profile to the actual derivation and output paths.
   Configure durable launches with the lane’s PostgreSQL database, pool and one slot.
   The [systemd fixture](../../../nixos-tests/kubernetes/managed-builder.nix) runs `--init-managed-nix` once for a fresh execution directory.
   Preserve that directory across restarts.
   Start the worker and check it directly.
   The chart advertises its IPv4 address through a selectorless Service and an EndpointSlice that declares readiness even if the worker is down.

### Install the fixed backend

Save a customized [backend.yaml](examples/backend.yaml) in the checkout root.
Set the evaluator hostname and match `evaluator.state` to the journal directory in the image’s `/etc/hydra/evaluator.json`.
Supply the actual builder nodes, addresses and ports.

```sh
chart=deploy/helm/hydra
helm install hydra-backend "$chart" -n hydra -f backend.yaml
kubectl -n hydra rollout status deployment/hydra-evaluator
kubectl -n hydra get services
```

Keep one writer per SQLite journal. This Deployment requests one replica
on one host and uses `Recreate` so a managed rollout stops the old Pod
before starting its replacement. Plan for an interruption during rollout.
A namespace does not isolate a host directory. After Pod deletion or
node loss, automatic replacement can overlap the previous writer.
Before permitting replacement writes, verify independently that the old
writer has stopped or fence it. To scale evaluation, provision a distinct
authority and journal for each evaluator as described below.

The chart check verifies the rendered strategy and mounts. The cluster
tests cover fresh installs and recovery on the original journal disk.
Migration from an existing release, upgrades, fencing competing producers
and recovery after losing that disk remain open.

### Add an independent evaluator for one jobset

Skip this step to share the first evaluator. Otherwise prepare a second
host with its own journal and the selected profile. To keep both evaluators
available during a builder outage, put them on hosts separate from both
builders. The [builder-loss test](../../../nixos-tests/kubernetes-hydra.py)
uses `kube4` and `kube2` for evaluation and `kube1` and `kube3` for builds.
Adjust the example node assignments before installing either release.

For a first evaluator on `kube2`, install the peer on `kube4` with the
customized backend values. Use a separate values file if the peer needs a
different image, port or journal path.

```sh
helm install hydra-peer deploy/helm/hydra -n hydra-peer --create-namespace -f backend.yaml \
  --set-json 'builders=[]' --set-string evaluator.hostname=kube4
kubectl -n hydra-peer rollout status deployment/hydra-evaluator
kubectl -n hydra-peer get service hydra-evaluator
```

### Connect the gateways

Save a customized [web.yaml](examples/web.yaml) in the checkout root.
Use the assigned ClusterIPs for `web.evaluator.host` and each lane’s `worker.host`.
Match ports, identities, evaluator arguments and realization profiles to the backend.
Each lane binds one jobset hostname to a database, pool and worker.
Set the Gateway, listener, writer Service and Secret names.

By default all lanes use `web.evaluator`. For [split evaluation](#add-an-independent-evaluator-for-one-jobset), edit just the selected lane in `web.yaml`.
Set the lane’s `evaluatorRoute` to the complete route, for example `{authority: peer-evaluator, host: 10.43.0.20, port: 50060}`.
Use its actual Service IP and a distinct authority. The lane’s `evaluator` still selects its profile.
Preserve the association with that journal on retries. This selects a producer per jobset and provides no automatic failover between journals.

By default only the primary starts.
The driver explicitly scales the Deployments and switches Service selectors for failover.
For [concurrent service](../../../nixos-tests/kubernetes-concurrent-gateways.py), add `--set web.concurrent=true` to the install.
In that mode, also check the rollout of `deployment/hydra-web-replacement` before expecting both hosts to serve the same routes.
Use synthetic data because the proxies log browser traffic in this mode.

```sh
chart=deploy/helm/hydra
helm install hydra-web "$chart" -n hydra -f web.yaml
kubectl -n hydra rollout status deployment/hydra-web-primary
kubectl -n hydra get deployments,httproutes
```

### Before the first submission

The default example shares an evaluator journal between two registries.
After the gateways initialize their schemas, allocate disjoint invocation numbers in each database.
The [test helper](../../../nixos-tests/kubernetes-hydra-web.py) checks that `hydra_jobset_run_registry.runs` is empty before setting the bounds and start of `hydra_jobset_run_registry.invocations`.
The browser test uses 1–1000 in `hydra_a` and 1001–2000 in `hydra_b`.
These finite ranges are for fresh test histories only.
Never reset a sequence on restart or reuse numbers from the journal.
The standalone registry listener’s `invocationRanges` option does not configure these databases.

Once both ranges are in place, check that the Gateway is programmed and the HTTPRoutes report `Accepted` and `ResolvedRefs`.
Point each hostname at the Gateway.
Check each jobset page for **Evaluate jobset**.
With the sample hostnames, public port and project, open
`http://first.hydra.test:30082/jobset/cluster/first` and
`http://second.hydra.test:30082/jobset/cluster/second`.

### Register a host worker for a named queue

The [host directory fixture](../../../nixos-tests/kubernetes-host-directory.py)
uses one managed systemd worker and a local named SQLite queue. PostgreSQL
retains executor registrations. A `builders` entry advertises the host
address, for example `192.168.1.1:20070`. Configure the queue’s
`realizationWorkers` with the assigned Service IP and port instead, for
example `10.43.8.9:20070`. Use the actual addresses in your cluster.

Check the named route through that Service and verify the listening PID
against the unit’s `MainPID` on the trusted host. Register its current
`InvocationID` with the directory using the saved role revision. Drain
before stopping the worker. The static EndpointSlice still declares
readiness while the listener is down. After restart, preserve the local
execution directory and check the new invocation before registering it
against the drained revision.

The route challenge checks the queue history, scope and claimant. It
cannot authenticate the host invocation or grant launch permission.
The fixture checks that an ungranted dispatch remains unavailable.
It leaves managed warm execution and replica scaling disabled.

The opt-in [managed warm host fixture](../../../nixos-tests/kubernetes-managed-warm-host.py)
uses the same selectorless Service with a PostgreSQL managed warm pool on
one fixed NixOS host. The test driver provisions one grant. Its
[directory callback](../../../lean-tests/gateways/ManagedWarmHostDirectory.lean)
checks the worker’s native pool identity and registers the Service address
under the separate wire history, scope and claimant. The stock client
checks that Start still fails until the gate admits that systemd invocation.
After completion and release the fixture drains the route, replaces the
supervisor on the original execution directory and checks receipt replay.
Helm supplies discovery only. The fixture neither schedules worker Pods
nor changes machine capacity.

The [writer-loss variant](../../../nixos-tests/kubernetes-managed-warm-writer-loss.py)
places the grant, launch gate, launch record and directory in one
synchronous CloudNativePG cluster. The client discards the Start reply
while the build waits in its sandbox. The driver crashes the writer host
and compares the promoted database with the original claimed occurrence
before letting the client retry. The retained worker and execution
directory stay on the same host. This check still uses explicit grants
and gate changes and does not exercise the browser or automatic scaling.

## Serve a scheduled managed warm jobset

For two gateway replicas and a fixed external systemd worker, use the
[managed host example](../../../examples/managed-warm-helm/README.md).
It provisions fresh histories on an existing protected writer and renders
matching role files. Its controller follows explicit operator intent.

The [two-guest K3s fixture](../../../nixos-tests/kubernetes-managed-warm-scheduled.py)
assembles one scheduled jobset. Its evaluator and stock worker run as separate
processes on the same guest and share its Nix store. The other guest hosts
the gateway Pod, two controllers and one PostgreSQL instance. This setup
tests gateway replacement. It does not cover independent store failure,
PostgreSQL promotion or publication to a receiver.

1. Provision the evaluator journal and pin its authority. Install the source
   registry, evaluator ledger and managed destination in three databases.
   The [fixture helper](../../../nixos-tests/KubernetesManagedWarm.lean)
   installs the matching policy and records the two ledger identities.
   Start the host worker and check its route through the Helm builder
   Service before enrolling its live supervisor identity.
2. Put the source writer in `remote.registry.postgres` and set
   `remote.registry.executable` to the image's absolute `psql` path.
   Under `remote.managedWarmQueue`, pin both histories, the worker scope,
   the wire history, the evaluation placement and the original selection.
   Give each of `evaluator` and `destination` read-only `registry` and
   `ledger` services in `/run/hydra/pg_service.conf`. Only the source
   registry needs a gateway writer. Keep controller credentials separate.
3. Use an image with the gateway, psql, gzip, curl and socat.
   Set these values to match the node and image. The gateway must be able
   to read root-owned files with mode 0400. Only its container mounts the
   two Secret keys. The HTTP probe checks the jobset list after startup.
   Check the exact run for durable state and progress.

```yaml
managedWarmGateway:
  hostname: kube2
  image: hydra-scheduled-gateway:fixture
  executable: /bin/hydra-web-gateway
  curl: /bin/curl
  socat: /bin/socat
  secret: scheduled-gateway
```

```sh
kubectl -n hydra create secret generic scheduled-gateway \
  --from-file=gateway.json --from-file=pg_service.conf
helm install scheduled deploy/helm/hydra -n hydra -f scheduled.yaml
```

Choose exactly one placement mode under `managedWarmGateway`.

- `hostname: kube2` pins one Pod to a fixed host. Only this mode accepts
  `acknowledgementClaim`.
- `hostnames: [kube2, kube5]` pins one Pod per distinct host. Each list
  entry creates a Deployment named `hydra-managed-warm-gateway-INDEX`,
  starting at zero. Keep the list order stable. Each Deployment uses
  Recreate, so a simultaneous image update can interrupt all replicas.
- `replicas: 2` creates one Deployment without node pins. Choose at least
  two replicas and provide an eligible host per replica. Optionally set
  `spreadZones: true` to prefer a balanced zone distribution. The rollout
  permits one unavailable replica and no surge so it can proceed on two
  hosts for two replicas. During that rollout only one gateway may be
  Ready. Avoid concurrent drains. With three replicas and only two
  eligible hosts, the third Pod stays pending even with zone spreading.

The chart does not install a PodDisruptionBudget. To manage voluntary
evictions separately, create one in the gateway namespace with
`spec.selector.matchLabels.app: hydra-managed-warm-gateway`. This selects
all gateway Pods in that namespace. Check the budget against the number
of Ready replicas before draining a host.

The gateway and proxy share the image and `imagePullPolicy`. The default
`Never` requires preloading on every eligible host. For a registry image
use an immutable digest, configure pull access and choose `IfNotPresent`
or `Always`.

Both replicated modes require separate hosts through Pod anti-affinity.
One `hydra-managed-warm-gateway` Service selects all Ready replicas on port
8080. All replicas mount the same Secret and use the same source writer,
protected histories and evaluator authority. Use a clean namespace when
changing placement modes to avoid overlapping selectors. Check the Service
endpoints before directing clients to it.

To observe retained
publication, configure the same `remote.namedPublication.archive` and
receiver endpoints for every replica. Keep the sender's acknowledgement
and its publication record together under the sender's lock. The
[replica fixture](../../../nixos-tests/kubernetes-managed-warm-gateways.py)
uses a separate receiving store and restricts both RPC listeners to its
test Pods. Provide authenticated routes appropriate to your network.
The chart does not install the archive, receiver or database cluster.

The single-gateway fixture driver supervises one request. It saves the exact `triggerId`
and force choice before posting to `/api/v1/jobsets/demo/scheduled/trigger`.
It checks the original scoped registry row before every invocation of
`hydra-evaluation-reconciler-postgres CONFIG TRIGGER_ID`. Unknown tokens
fail. Reuse the saved token after restart. There is no automatic trigger
scan. Keep the evaluator roster dedicated because admission and visits
can cover that roster even though transfer targets one trigger.

The reconciler takes the same pins under top-level `managedWarmQueue`,
a read-only source registry and writable evaluator ledger and destination.
Run it repeatedly against the configured project, jobset and evaluator route.
Transfer registers the child. Run `hydra-scheduler-postgres schedule-managed-warm CONFIG`
separately to grant and dispatch work. The fixture checks the selected output
through the original run URL while evaluation remains open. Successful
direct evaluation still holds capacity until the operator explicitly trusts
that producer's exit as quiescence with `trustDirectSuccess`.

### Run concurrent managed coordinators

If the same release enables the evaluator, `managedWarmCoordinators`
requires `evaluator.postgresJournal`. The standalone evaluator still supports
a local journal. For an external evaluator, leave `evaluator.enabled` false
and verify its protected history separately.

Helm cannot check the contents of the Secrets or connect the two roles
automatically. Configure both coordinators with the evaluator Service's
IPv4 address or DNS name, port and provisioned journal authority. Match the gateway
profile to the evaluator. The PostgreSQL Pod example uses direct evaluation.
Only set `trustDirectSuccess` in the roster configuration if successful
exit proves that all work has stopped. A managed Iets profile requires
a capture host and a verified join.

Provision the managed histories and worker first. Use a dedicated evaluator
roster for this jobset. Run
`hydra-evaluation-reconciler-postgres --install-roster reconcile.json`
once with the exact project, jobset, histories, placement and trust policy.
Give each coordinator the same evaluator endpoint, worker Service and
authoritative database routes. Protect one immutable Secret containing
`reconcile.json`, `schedule.json` and `pg_service.conf`, with all service
file references set to `/run/hydra/pg_service.conf`. Include the source
reader and the ledger and managed writers. Keep trigger submission,
host actuation and publication credentials separate.

```yaml
managedWarmCoordinators:
  replicas: 2
  spreadZones: true
  image: hydra-scheduled:fixture
  scheduler: /bin/hydra-scheduler-postgres
  reconciler: /bin/hydra-evaluation-reconciler-postgres
  secret: coordinator-settings
```

The default pair requires distinct hosts. Kubernetes can replace either
Pod on another eligible host. Optional `spreadZones` favors balanced
placement across labeled zones. Rolling updates replace one Pod at a
time without requiring an extra eligible host. Pod readiness alone does
not establish that either role advanced its cursor.

Preload the same image on all eligible hosts or set `imagePullPolicy` and use
a pinned registry image. Each Deployment runs `--poll-roster` and
`schedule-managed-warm` concurrently. Polling requires an installed
cursor. Its optional `interval` is a positive uint32 in milliseconds
(default 1000). A visit error is reported and retried from the shared
cursor on later passes. Each Pod has a read-only root filesystem and
needs no private token file. Keep database histories and evaluator
journal authority available independently of either Pod. Use a new
Secret name for coordinated changes and fence incompatible writers
before changing policy. These replicas do not replace the exclusive
worker host controller or the archive and receiver.

For a plain fleet with a fixed worker Service, set
`managedWarmCoordinators.advertisePlainRoute: true` to run
`advertise-managed-warm /run/hydra/schedule.json` in every coordinator
Pod alongside scheduling and reconciliation. The default is false.
Use an instance-aware `hydra-managed-warm-worker-postgres` listener.
The chart’s ordinary `hydra-realization-worker` lacks this check. Authenticate the
listener and bind its instance identifier to the admitted worker.

Each observer reads the configured claimant and route from the same
Secret. After verifying the listener’s instance it can enroll an unused
role or refresh the same active address. PostgreSQL compares admission
and directory revision under lock. Competing observers retry from fresh
reads. Losing a Pod leaves no directory state to recover from its disk.

Leave this option off for controlled intake and leased host management.
Helm cannot inspect the existing Secret. At startup the observer rejects
`controlledIntake: true` or a configured `controllerTerm`. Even if the
Secret omits the mode, the writer rejects a plain update on a controlled
installation. Pod readiness does not establish route registration.

For one managed jobset with multiple eligible workers, provision a grouped
PostgreSQL policy and set `managedWarmCoordinators.groupedManaged: true`.
Use `groupedManaged: true` in both JSON configurations in the Secret.
Install the grouped evaluator roster once before starting the replicas.
Each scheduler runs `schedule-managed-warm-group` with the complete ordered
worker roster and one protected registration cursor. Reconciliation still
polls the protected roster. This profile schedules live workers.

To register their routes automatically, also set
`managedWarmCoordinators.advertisePlainRoute: true`. Each coordinator then runs
`advertise-managed-warm-group /run/hydra/schedule.json` as its observer.
Configure one fixed Service per claimant in placement order. Before writing
a route the observer checks the admitted instance at its Service and
compares that role’s directory revision. An unchanged registration gives
no fresh evidence of listener health. A failed comparison leaves other
successful registrations in place. Verify each role separately. When the
observer is disabled, supply verified directory routes independently.

### Bootstrap managed PostgreSQL worker Pods

Start with the protected destination from `hydra-managed-warm-setup-postgres`.
Copy its native `history`, `wireHistory`, `scope`, `pool` and `resourceLimits`
into [`managedWarmWorkers`](examples/managed-warm-workers.yaml). Supply one
named worker for every claimant in that fleet. Use canonical decimal strings
for claimants and quote resource maxima above 9007199254740991. A worker's
history annotation uses the wire history. Its JSON also carries the native
PostgreSQL history and the complete claimant roster.

**Before creating any worker, validate the render outside Helm.** The chart
has neither the protected setup receipt nor the live inventory. Refuse to
proceed on missing evidence or any mismatch:

* Match the ordered worker names and claimants against
  `managedWarmQueue.rule.placements` (`id`, `worker`, `claimant`), not just
  a set of names. Check the complete placements against the approved inventory,
  including operation, launch profile, target store and demand.
* Check `history` against `destination.ledgerHistory`, `wireHistory` and
  `scope` against the queue and `pool` and the full ordered `resourceLimits`
  against its destination. Match every name and exact integer maximum,
  including zero. Use the same binding and roster in the scaler.
* Check each builder pool and initial replica count against the approved
  inventory. The initial warm set must match the scaler's `baseline` flags
  **by worker and claimant**, not just by count. Recheck the scaler roster
  with the actual Deployment UIDs after creation.

By default each bootstrap includes a worker Service. If a foundation already
owns **all** worker Services, set `managedWarmWorkers.externalServices: true`
only after independently verifying them. Check the namespace and worker
name, exact selector (`hydra.io/worker`, `hydra.io/claimant`,
`hydra.io/autoscale: "true"`) and `grpc` TCP port with
`appProtocol: kubernetes.io/h2c` targeting the configured worker port
(numerically or via the named `grpc` port). Check the intended network
policy as well. This option omits only the embedded Services; the chart
does not look them up, create replacements or adopt them.

Supply a versioned, immutable PostgreSQL Secret to each worker. Its `pg_service.conf`
defines the `[managed]` writer service. The worker mounts it and any referenced
certificate files at `/run/hydra/postgres`. When fetching inputs, give each
launch scope a fixed HTTP(S) binary cache and provision its trusted Nix public
key. Optional `cacheSecret` and `cacheCASecret` supply `netrc` and `ca.crt`
respectively. A Secret name may be shared across workers only for the same
role. For example, a PostgreSQL Secret for one worker cannot also be a
`cacheSecret` or registry pull Secret for another. Without an advertised
cache, provide the exact derivation closure in the worker store before
allowing Start.

Build the stock worker image with `nix build .#hydra-managed-warm-worker-postgres-pod-image`.
The result is an OCI archive tagged `stock` for the selected Linux system.
It contains `/bin/hydra-managed-warm-worker-postgres-pod`, `/bin/sh`, `chmod`,
and stock Nix with an initialized writable local store and `nixbld` users.
The chart runs it as root in a privileged Linux Pod with private process and
mount namespaces. Derivation inputs and site credentials come from the
deployment. Use a registry reference and set `imagePullPolicy` to
`IfNotPresent` or `Always` to pull the image. The default is `Never` for a
preloaded image.

For **signed, elected** fleets, verify the saved worker-only render with
`deploy/helm/verify-workers.py` (Python 3 with PyYAML). It compares the render
to the original grouped `receipt.json` and a separately approved `plan.json`.
Use this plan format, replacing **all** example values with site data:

```json
{
  "namespace":"hydra", "pool":"warm",
  "history":"11111111111111111111111111111111",
  "wireHistory":"2222222222222222222222222222222222222222222222222222222222222222",
  "scope":"3333333333333333333333333333333333333333333333333333333333333333",
  "resourceLimits":[{"name":"cpu","maximum":2}],
  "placements":[{"id":"builds","worker":"worker-builds-1","claimant":"1101",
    "operation":"81","profile":"builder","targetStore":"local","demand":[{"name":"cpu","units":1}]}],
  "workers":[{"name":"worker-builds-1","claimant":"1101","baseline":true,
    "port":20070,"builderPool":"builds"}]
}
```

`placements` is the entire ordered setup rule. `workers` binds each intended
scaler identity and its warm flag to the approved port and pool. Use an exact
JSON integer for every maximum. If Services are external, pass
`--services services.json` with a `kubectl get -o json` List of just those
ClusterIP Services. Do not gather them through an unchecked pipeline.
The verifier checks correspondence, not Secret contents, IAM, image trust,
network reachability, freshness of the saved inputs or live Deployment UIDs.
Keep these files private. In a new directory, with site inputs prepared:

```sh
set -eu
umask 077
helm template workers deploy/helm/hydra -n hydra -f site-workers.yaml \
  --show-only templates/managed-warm-worker-bootstrap.yaml > records.yaml
python3 deploy/helm/verify-workers.py receipt.json plan.json records.yaml
yq -r '.data["workers.yaml"]' records.yaml > workers.yaml
kubectl -n hydra create -f workers.yaml
```

Use `yq` v4 and preserve the YAML document separators. For unsigned cold
workers perform the manual binding checks above instead of the signed
preflight. Never use a failed preflight as permission to fall back.

Each Helm result holds manifests for one worker in a bootstrap ConfigMap.
The worker Deployment, immutable settings and any included Service are created
outside the Helm release. A later render or upgrade changes only the bootstrap records.
If the create is interrupted, inspect the existing objects and create only
the missing resources. Record the actual Deployment UIDs for the scaler
roster. Never apply a bootstrap manifest over a live Deployment or infer
its UID from its name. Every Deployment uses `Recreate` and starts at zero
unless configured for a warm start below. After creation only the scaler
controls replicas and ownership labels. Use a protected drain and fence the
current scaler before replacing a worker or changing its configuration.

The Pod binds its supervisor to the Downward API UID. Its private execution
volume holds the one-shot startup marker until deletion. A restarted
container under the same UID cannot launch a second supervisor. Deleting a
Pod supplies no join evidence for an outstanding charge. The gRPC readiness
probe checks the listener. The managed route observer separately challenges
the admitted UID through the stable worker Service before publishing it to
the directory. Grant access to that route only to the configured callers.

#### Publish signed outputs to private S3

For the whole fleet, use [managed-warm-publication.yaml](examples/managed-warm-publication.yaml)
instead of the default worker example. Set `managedWarmWorkers.publicationCache`
with `privateS3Cache.bucket`, `privateS3Cache.region`, `signingKeySecret` and
`serviceAccountName`. This enables the worker's native signed publication and
closure verification before success. With trusted advertised inputs it also
enables `importAdvertisedSignatures` before launch. Without advertised inputs
that flag is omitted. The immutable ConfigMap name includes a hash of its
contents; the Deployment and Service keep the stable worker name.

* Pre-provision a dedicated writer ServiceAccount (for example,
  `hydra-cache-writer` with EKS Pod Identity or IRSA). Grant only the access
  needed to publish and verify this cache. Kubernetes API token automount
  stays disabled. Use a separate read-only identity for recovery.
* Supply a separate immutable Secret containing `signing-key`. Only that file
  is mounted, read-only, mode `0400`, at `/run/hydra-cache/signing-key`.
  Keep key material and AWS credentials out of values. Use distinct Secrets
  for signing, output credentials, input trust, PostgreSQL and registry pulls.
* Replace `nodeSelector` and `tolerations` with `builderPool` on each worker.
  Label and taint the intended nodes `hydra.io/builder=<builderPool>`
  (`NoSchedule`). Workers require different hosts within the namespace, request
  `500m` CPU and `1Gi` memory and mark their Pods unsafe for autoscaler eviction.
  Set each `baseline` to the same boolean as the scaler roster: `true` starts
  one replica, `false` starts zero. Allow enough nodes for the warm baseline
  and any additional workers that must run concurrently.

For Garage on an isolated test network, replace just the publication settings:

```yaml
managedWarmWorkers:
  publicationCache:
    privateS3Cache:
      bucket: hydra-cache
      region: garage
      endpoint: http://infra:3900
      compression: none
    signingKeySecret: hydra-cache-key
    serviceAccountName: hydra-cache-writer
    credentialsSecret: garage-writer
```

Use a ServiceAccount without a cloud role for this case. `credentialsSecret`
requires an explicit endpoint and supplies only `credentials`, a mode `0400`
read-only AWS shared credentials file. This sets `AWS_CONFIG_FILE=/dev/null`
and disables EC2 metadata lookup. Endpoints must be HTTP(S) origins with no
path, credentials, query or fragment. Use HTTPS outside disposable tests.
Compression, if specified, is `none`, `xz`, `bzip2` or `zstd`.

### Run elected PostgreSQL scaler replicas

Use a separate release in the worker namespace. Start with a fresh
`hydra-managed-warm-setup-postgres` installation with `reserveWhileCold`
and `scalerElection` both true. Keep the original protected PostgreSQL writer,
exclude rollback and stop any other writers of worker replicas or owner
labels. The suspended host intake profile is incompatible.

Copy `pool` and the entire `resourceLimits` array together from the
protected destination binding, `managedWarmQueue.destination`. Omitting
both selects the original setup defaults of `warm` and one CPU. These
values identify the existing reservation history. Changing a value here
cannot resize the pool. Resource names must be distinct. Zero limits and
an explicitly empty array are preserved. Helm may round large YAML numbers.
Use canonical quoted decimal digits for maxima above 9007199254740991.
The chart passes exact integer maxima up to 9223372036854775807 to the scaler.

Each claimant uses one Deployment with zero or one desired replica.
Set its `baseline` to true to keep it warm without a charge. Set
`parallelism` to run independent groups of workers concurrently. It
defaults to one serial lane. Each election covers the full roster with
one shared idle grace period. For independently elected pools, use
separate managed databases and worker namespaces, each with its own
release, pins and timing policy. Node provisioning remains external.

Supply a versioned, immutable Secret containing only `pg_service.conf`
with a `[managed]` libpq service for the managed writer. Keep credentials
out of Helm values. Use an image containing the wrapped
`hydra-managed-warm-scaler-postgres` and `kubectl` at the indicated paths,
with access for UID and GID 65534. Provide at least one eligible host per
replica. The optional zone spread preference leaves hostname separation
mandatory.

Replace the sample pins with `managedWarmQueue.destination.ledgerHistory`,
`managedWarmQueue.wireHistory` and `managedWarmQueue.scope` from setup.
Supply the full ordered claimant roster and exact existing Deployment
UIDs. Each worker must use the Recreate strategy, matching history and
scope annotations and the worker, claimant and autoscale labels.

```yaml
managedWarmScaler:
  image: registry.example.org/hydra-scaler:release
  imagePullPolicy: IfNotPresent
  executable: /bin/hydra-managed-warm-scaler-postgres
  kubectl: /bin/kubectl
  secret: managed-writer-v1
  pool: warm
  resourceLimits:
    - name: cpu
      maximum: 1
  parallelism: 1
  replicas: 2
  spreadZones: true
  history: "11111111111111111111111111111111"
  wireHistory: "2222222222222222222222222222222222222222222222222222222222222222"
  scope: "3333333333333333333333333333333333333333333333333333333333333333"
  intervalMs: 1000
  graceMs: 60000
  electionQuietMs: 120000
  workers:
    - name: builder
      uid: "replace-with-the-deployment-uid"
      claimant: "19"
      baseline: false
```

```sh
helm install scaler deploy/helm/hydra -n hydra -f scaler.yaml
kubectl -n hydra logs -l app=hydra-managed-warm-scaler --prefix
```

An immutable ConfigMap supplies the roster and kubeconfig. Each Pod
uses a rotating ServiceAccount token and the namespace CA. The Role
permits listing Pods and ReplicaSets across the namespace and reading
and patching the named Deployments. A patch can change their entire
specification. Use trusted images and isolate unrelated workloads.
The only writable mount requested by the Deployment is an ephemeral
client cache. There is no persistent controller volume.

Choose a quiet interval longer than healthy startup, installation on
every Deployment and a complete round of worker turns. A stalled worker
can trigger replacement. A waiting Pod logs `standby` when it observes
progress. Check the epoch and pulse in
`hydra_resource_reserved.warm_fleet` and the `hydra.io/scaler-owner`
labels to distinguish ownership from Pod readiness. The new epoch fences
older database writes. Each Deployment still requires its own owner
update to exclude delayed API requests. The Deployment restarts failed
processes and every contender waits again. Preserve the grant ledger
and Deployment histories across replacements. Quiesce all contenders
before changing policy, writer lineage or worker identities. Remove the
old release before replacing the immutable configuration.

### Observe managed publication

Set `managedWarmGateway.acknowledgementClaim` to the name of an existing
volume claim in the release namespace. Only the gateway container mounts
it, read-only at `/run/hydra-acknowledgements`. Omit the setting for the
original gateway without publication files.

Give the sender write access to the same directory. Keep each confirmed
file, its `.publication` association and its `.lock` file together. Reserve
the staging names too. Protect the directory against replacement, rollback
and aliases. The reader opens the original regular lock file and takes a
shared lock. An independent file copy or a symlink from a Secret projection
cannot provide this coordination. Test shared and exclusive locking and
same-directory atomic rename across all participating mounts.

Add `remote.namedPublication` to the gateway Secret. Set `receiver`, the
trusted observation endpoint’s `host` and `port`, `maxBytes`, `deadlineMs`
and `acknowledgements`. Each entry uses `project`, `jobset`, a decimal
`invocation` string, the `job` path as an array, `output` and an absolute
`path` such as `/run/hydra-acknowledgements/ack`. Keep the original
registration, worker and receiving store identities pinned. The gateway
checks the exact retained artifact again when reading the historical run.

The `kubernetes-managed-warm-publication` test issues the order on the
original worker after retirement and before source garbage collection.
It uses the ordinary sender with signed Nix copy through mutually
authenticated channels to the other guest. Its local persistent volume
pins the replacement gateway to the sender node. This supports pod
replacement on that node only. Reading these files from another node
requires a shared volume with verified locking and protected histories.

The [archive variant](../../../nixos-tests/kubernetes-managed-warm-archive.py)
moves the gateway to the receiver node behind the same Service. Omit
`acknowledgementClaim` and replace `remote.namedPublication.acknowledgements`
with `archive` containing `host`, `port` and `maxBytes`. Keep the separate
receiver endpoint. The sender runs `hydra-publication-archive` against the
original records. The fixture trusts local pod traffic from the gateway and
uses a separately authenticated RPC channel between nodes. The sender must
remain reachable to confirm publication.

The [transfer variant](../../../nixos-tests/kubernetes-managed-warm-transfer.py)
runs managed Iets on a third guest. It selects `ci.job` and exports the
derivation and its inputs to a signed HTTP cache while evaluation is open.
The builder and the receiver both start without that derivation, its
generated input or its output. The evaluator and receiver disable local
builds.

In this variant staging is an explicit operator step. The worker expects
a local derivation. The driver checks the first report against the original
registration and runs [the staging helper](../../../nixos-tests/KubernetesManagedWarmTransfer.lean)
on the builder. With the cache hidden this fails before the scheduler starts.
No realization grant or launch exists at that point. This checks a provisioning
failure before admission.

After exposing the cache the driver compares the checked receiving closure
with the evaluator’s metadata and checks the output declared by the staged
derivation. It stops the cache and starts the scheduler. The original build
must settle before evaluation seals. The managed producer releases its
charge without trusting a direct exit. The publication test then checks
delivery and recovery on the independent receiver. The PostgreSQL writer
and receiver still share one guest.

The [advertised variant](../../../nixos-tests/kubernetes-managed-warm-advertised.py)
uses the same three stores. Set `advertisedDerivationCaches` in the host
worker’s configuration to map the local profile `ci` to the evaluator’s HTTP
cache URL. The operator provisions the trusted keys. The worker checks
the advertised closure inside Start. The fixture disables positive and
negative narinfo caching on the builder so each retry observes the origin.

With the root advertisement hidden, the scheduler grants capacity and
the worker leaves the assignment pending. A missing derivation archive
then leaves just the new input in the builder’s store. Removing that
input’s advertisement blocks Start again. Each failed pass must retain
the original charge without a launch claim, local handoff or executor
or build unit start. After restoration the same assignment must finish
before the evaluator seals. The cache must serve exactly one successful
body for each of the two new archives across all attempts. The independent
receiver then checks delivery and recovery as in the transfer variant.

The [advertised writer-loss variant](../../../nixos-tests/kubernetes-managed-warm-advertised-writer-loss.py)
places the trigger registry, evaluator ledger and managed realization
database on one synchronous CloudNativePG cluster. Its three database
guests are separate from the evaluator, builder and receiver. The driver
crashes the current primary’s guest after the third failed pass, while
the input advertisement is still missing and before any launch claim.
It compares the promoted Pod’s two charges, registration, directory and
scheduler cursors with the original rows. The builder and controller
must reach the promoted Pod through their unchanged libpq profiles.
One more scheduler pass must fail on the missing advertisement before
restoration and completion. This tests one database host loss between
passes. All application hosts and their local stores survive.

## Scale reusable realization workers

Start with [workers.yaml](examples/workers.yaml). Each direct worker gets
a ConfigMap, a Recreate Deployment and a stable gRPC Service. The separate
`builders` list advertises host-managed endpoints.

Follow the [deployment walkthrough](../../../docs/manual/HydraDocs/Deployment/Autoscaling.lean)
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
   workers, see [per-store accounting](../../../docs/manual/HydraDocs/Deployment/Placement.lean)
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

### Refresh the directory after Pod replacement

This optional step is for a named queue with a PostgreSQL executor
directory. Leave the scaler running. A replacement can become Ready and
receive Service traffic while the directory still shows the old Pod UID.

On the ledger host, set `executorDirectory.psql` in the queue to the
absolute `psql` path and configure the fixed Service in `realizationWorkers`.
Use `hydra-scheduler directory QUEUE provision` once for a new directory.
For each route, save the JSON from the following command to a file.

```sh
hydra-scheduler directory QUEUE show realization CLAIMANT > OBSERVATION
```

Pass that file as `OBSERVATION` to
`hydra-scheduler directory QUEUE register OBSERVATION INSTANCE HOST PORT`.
For a worker with no Pod yet, use a distinct label such as `cold-20` for
`INSTANCE`. Keep the Service enrolled so the first grant can wake the worker.

On NixOS, import the [observer](../../../nixos-modules/worker-observer.nix)
once per claimant on the ledger host. Unit names use only the claimant
number, so keep these numbers distinct across queues on that host.
Use an unsigned 64-bit decimal string without leading zeros.
Here `hydra` is the Hydra flake input.

```nix
imports = [
  (import "${hydra}/nixos-modules/worker-observer.nix" {
    scheduler = hydra.packages.x86_64-linux.hydra-scheduler;
    user = "hydra";
    queue = "/etc/hydra/queue.json";
    pool = "/etc/hydra/observer-pool.json";
    claimant = "20";
    intervalSeconds = 30;
  })
];
```

Match the scaler's absolute ledger path, history, scope and Deployment pins.
Give the NixOS user read access to the protected SQLite files and a
kubeconfig that can get the Deployment and list Pods and ReplicaSets.
Configure libpq in the systemd service to reach the same PostgreSQL writer
with permission to update the directory. The service does not inherit
your shell settings. Helm installs neither the observer nor its credentials.

The timer runs `hydra-scheduler directory QUEUE refresh-kubernetes POOL CLAIMANT`.
The interval starts when each run finishes. Check
`journalctl -u hydra-worker-observer-20.service`.

* `ready` confirms or updates the observed Pod UID at the fixed route.
* `unavailable` leaves the enrollment unchanged.
* `disabled` means the role was missing or draining.

A failed run may have committed an update. The next run reads the role
again. Never automate refresh with `register`, which can undo a drain.
Refresh cannot open the launch gate.

Keep only one observer active per claimant. Before handoff, stop its timer
and service and prevent the previous host from restarting it. The timer
provides no leader election or database failover.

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
scaler and any observer timers and services. Verify the Deployment UIDs
and Service addresses before restarting them. Fence workers using older
`daemon` bindings. Upgrade the ledger
offline with older writers fenced. Use matching worker, authority and
scaler versions. Mixed rollouts are unsupported.

## Check the setups on K3s

The Linux [`helm-chart` check](../../../nixos-tests/helm/) renders the examples offline.
For the [NixOS tests](../../../nixos-tests/default.nix), use x86-64 Linux with KVM.
Each test creates its own cluster with fixture-specific values.
Run one at a time and allow room for images and the host in addition to guest memory.

| Test | What to check | Guest memory |
| --- | --- | --- |
| [`kubernetes-host-directory`](../../../nixos-tests/kubernetes-host-directory.py) | Replace a systemd supervisor while keeping one Service and execution directory. Check explicit re-enrollment and refusal of ungranted work. | 8 GiB |
| [`kubernetes-managed-warm-host`](../../../nixos-tests/kubernetes-managed-warm-host.py) | Check route enrollment, closed-gate refusal, admitted stock Nix execution and replay across supervisor replacement. | 8 GiB |
| [`kubernetes-managed-warm-scheduled`](../../../nixos-tests/kubernetes-managed-warm-scheduled.py) | Reconcile a saved trigger, realize its first report and replace the gateway before sealing evaluation. | 8 GiB |
| [`kubernetes-managed-warm-transfer`](../../../nixos-tests/kubernetes-managed-warm-transfer.py) | Stage a signed derivation on a cold builder, build before the remote evaluator seals and publish to a third store. | 10 GiB |
| [`kubernetes-managed-warm-advertised`](../../../nixos-tests/kubernetes-managed-warm-advertised.py) | Retry a charged assignment after missing cache inputs and reuse the partially copied closure before seal. | 10 GiB |
| [`kubernetes-managed-warm-advertised-writer-loss`](../../../nixos-tests/kubernetes-managed-warm-advertised-writer-loss.py) | Lose the synchronous database writer with a partial input copy and retry the same charged assignment before launch. | 22 GiB |
| [`kubernetes-managed-warm-host-writer-loss`](../../../nixos-tests/kubernetes-managed-warm-writer-loss.py) | Lose the synchronous writer during a stock build. Retry through the original Service and replay completion after supervisor replacement. | 16 GiB |
| [`kubernetes-managed-builders`](../../../nixos-tests/kubernetes-managed-builders.py) | The backend advertises two host builders without an evaluator or web release. Check separate grants and outputs. | 8 GiB |
| [`kubernetes-hydra`](../../../nixos-tests/kubernetes-hydra-writer-loss.py) | Promote a writer, settle the held work, then rebuild and replay both submissions. | 16 GiB |
| [`kubernetes-hydra-evaluator-loss`](../../../nixos-tests/kubernetes-hydra-evaluator-loss.py) | Reboot the evaluator on its retained disk. The sealed evaluation survives and the open one stays pending. | 16 GiB |
| [`kubernetes-hydra-builder-loss`](../../../nixos-tests/kubernetes-hydra-builder-loss.py) | Two evaluators and two builders. A fresh submission completes evaluation while its build waits for the original uncertain grant. | 16 GiB |
| [`kubernetes-hydra-source-loss`](../../../nixos-tests/kubernetes-hydra-source-loss.py) | Stop the evaluator cache before staging. The driver explicitly prepares two cold workers from a signed mirror, then verifies both builds and replays through the original ingress. | 16 GiB |
| `kubernetes-concurrent-gateways` | Both web replicas serve one jobset. Recover the receipt after losing the answering gateway. | 16 GiB |
| [`kubernetes-concurrent-gateways-writer-loss`](../../../nixos-tests/kubernetes-concurrent-gateways.py) | After gateway and writer loss, replay through the same ingress. Build a second jobset while the first worker daemon is down, then restart it on the same host and verify both original and queued builds. | 16 GiB |
| [`kubernetes-concurrent-gateways-cold-replay`](../../../nixos-tests/kubernetes-concurrent-gateways.py) | After losing the answering gateway and writer, discard the remaining gateway’s local state before the first retry. Recover the same trigger through the original ingress and check that the active build keeps its claim. | 16 GiB |
| [`kubernetes-warm-pool`](../../../nixos-tests/kubernetes-warm-pool.nix) | Grant-driven scaling, reuse and Pod replacement | 8 GiB |
| [`kubernetes-warm-pool-all-cold`](../../../nixos-tests/kubernetes-warm-all-cold.py) | Start both Deployments at zero, commit two held grants, admit the exact worker Pod UIDs, realize both outputs, and retire both Deployments to zero after settlement. | 8 GiB |
| [`kubernetes-warm-directory`](../../../nixos-tests/kubernetes-warm-directory.py) | Check PostgreSQL directory refresh and explicit re-enrollment after drain. Replace a busy Pod and verify that its claim stays charged while a peer completes fresh work. | 8 GiB |
| [`kubernetes-warm-directory-stale-downscale`](../../../nixos-tests/kubernetes-warm-stale-downscale.py) | Delay a request to scale B to zero, replace the scaler and require a version conflict when the old request arrives during the next build. Check drain after settlement. | 8 GiB |
| [`kubernetes-warm-directory-terminating-pod`](../../../nixos-tests/kubernetes-warm-terminating-pod.py) | Delete a busy Pod, check that the Ready successor refuses the original Start during termination and verify that the charge survives while a peer completes fresh work. | 8 GiB |
| `kubernetes-warm-pressure` | CPU pressure prepares a standby before its grant | 8 GiB |
| [`kubernetes-warm-jobset`](../../../nixos-tests/kubernetes-warm-jobset.py) | Two host evaluators instantiate the same derivation. Replace the standby before claim, then crash the scaler during its build. Check that the busy Pod survives idle grace and contracts after settlement. Submit a third jobset on the baseline worker. | 10 GiB |
| [`kubernetes-warm-jobset-queue-reboot`](../../../nixos-tests/kubernetes-warm-queue-reboot.py) | Crash the sole queue host while A builds. Reboot with its disk intact, compare both SQLite histories, replay the held work and run the standby and fresh job checks. | 10 GiB |
| [`kubernetes-warm-jobset-queue-relocation`](../../../nixos-tests/kubernetes-warm-queue-relocation.py) | After the queue VM exits, attach the retained data disk to a cold host. Replay the original grant while A still builds, replace the scaler and accept fresh work. | 12 GiB peak |
| [`kubernetes-warm-jobset-writer-loss`](../../../nixos-tests/kubernetes-warm-postgres.py) | Lose the synchronous PostgreSQL executor directory writer while A is building. Compare the promoted routes and the held grant. Require B to remain ineligible until explicit enrollment, then run the standby replacement and fresh job checks above. | 16 GiB |
| [`kubernetes-warm-transfer`](../../../nixos-tests/kubernetes-warm-transfer.py) | Stage inputs from a signed cache and compare placement with `kubernetes-warm-transfer-reference`. | 10 GiB per run |

The concurrent gateway tests share one evaluator. The warm tests use Helm
only for worker Pods and their Services and configuration. Their scheduler,
authority listeners and any evaluators run outside those Deployments.
The fixed web lanes do not automatically send work to the warm pool.
In the warm writer-loss test CloudNativePG replicates the executor
directory. The browser, registrations, named SQLite ledger and scaler
stay on `kube2`. Both evaluator journals and both worker hosts survive
the directory writer loss.

The stale downscale variant retains the SQLite grant ledger and PostgreSQL
directory on the server. A test wrapper saves the old scaler’s exact
Kubernetes PATCH after the launch gate closes. After the next grant, a
server dry run checks that the old request could still remove the Pod.
The replacement scaler must change the Deployment version before it
admits the same Pod again. The driver delivers the delayed request during
the next build and checks that the server rejects it. This tests a delayed
request before acceptance. A deletion already accepted by Kubernetes
can still take effect later.

The terminating Pod variant tests an accepted deletion. At zero replicas
the driver adds a kubelet pre-stop delay to B’s next rollout. During a
build it deletes B’s Pod and waits for its successor to become the sole
Ready Service endpoint. It checks both Pod identities, the old worker’s
active reply and the host daemon’s sandboxed builder before and after
scaler passes across the idle grace period. The replacement must refuse
the original binding and Start. After the old Pod disappears, the test
checks that the original launch remains charged while A completes fresh
work. It leaves the builder’s final state unresolved.

The queue reboot test instead stops the entire `kube2` VM. The driver
waits for it to exit before restarting it on the same disk. It restores
only the transient configuration and starts the authorities and site again.
The queue is unavailable during the outage.

At `1d358fba` the relocation test stopped before submission. The evaluator
on `kube3` reported “address already in use” on startup with port 50060.
The log did not identify the competing socket. Warm jobset tests with
evaluators on the worker hosts reserve TCP port 20060 in those guests.
They check the listening process against the active service and probe
gRPC health from the queue host before submitting work.

The relocation variant passed at `6394042a` with K3s cluster state on
`kube1`. Four guests have 4 GiB RAM and 20 GiB root disks each. Only
three run at once.
After `kube2` exits, the driver moves its 512 MiB data disk to `kube4`,
which boots with a fresh root. The two SQLite histories travel together.
The driver checks the disk identity, reassigns the authority address
`192.168.1.240` on the private test network and compares both complete
histories before reopening the authorities. The original worker Pod
kept its claim and builder through browser replay on the new host.
The replacement scaler drained the standby after settlement and the
baseline worker completed a fresh submission.

These drills depend on excluding the old writer and retaining the
original disk. The history and scope pins alone cannot fence another
writer. The chart supplies neither automatic relocation nor replicated
queue storage. PostgreSQL directory promotion cannot recover a lost
warm launch gate or grant ledger.

Choose a test from the table and set `scenario` to its name.

```sh
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
scenario=kubernetes-hydra
nix build -L --no-link ".#hydraJobs.nixosTests.$scenario.x86_64-linux"
```

See [Verification](../../../docs/manual/HydraDocs/Verification/Completion.lean)
for the full scenarios and remaining checks.
