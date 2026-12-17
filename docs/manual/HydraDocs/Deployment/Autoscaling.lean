import HydraElasticityLaws.WarmPool.Lifecycle
import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"
set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Autoscaling direct realization workers" =>
%%%
tag := "warm-worker-deployment"
%%%

Each {bpref "warm-pool-controller"}[warm pool] claimant has one Deployment, one stable Service and a target of zero or one replica. A baseline, held grant or {ref "warm-pressure-deployment"}[pressure rule] can request one replica. A pending request alone cannot.

:::table +header
* * Controller
  * Decision
* * Queue
  * Checks placement against limits and charges grants. Optional {ref "highs-placement-deployment"}[HiGHS] proposes placements.
* * Scaler
  * Controls replicas and launch gates. A Ready Pod can lack available capacity.
* * Host Nix daemon
  * `max-jobs` bounds concurrent local builds. `cores` supplies the `NIX_BUILD_CORES` hint. Pod limits exclude delegated builds.
:::

Allocate distinct claimant numbers to workers and unrelated evaluators. Check retained grants before reuse. Every held assignment counts, even an evaluator grant using different resources. The {ref "cpu-arbitration-deployment"}[freeze and thaw controls] require isolated managed builds and exclude these daemon builds.

The {ref "eks-worker-design"}[AWS design] considers adding and removing hosts. New pools require an image and queue before {ref "kubernetes-helm-deployment"}[chart installation]. For existing pools see {ref "warm-worker-inspection"}[inspection], {ref "worker-loss-deployment"}[worker loss] and {ref "replace-scaler-deployment"}[scaler replacement].

# Prepare the worker image

* *Platform.* x86-64 Linux, private cluster, Bash, Nix with flakes, GNU tar, jq, Helm and kubectl.
* *Routes.* The ledger host needs Service IP access. Pods need its {ref "named-authority-deployment"}[protected listeners]. Replace `192.0.2.2`, `kube1` and `kube3` throughout.
* *Trust.* Use trusted nodes and images. Daemon socket access permits host build requests.

Run from the checkout. Keep the same shell through Helm installation.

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

*Offline K3s.* Transfer the archive to each selected node as `worker.tar.gz`. Import it on each and verify the exact tag.

```
sudo k3s ctr images import worker.tar.gz
sudo k3s ctr images list --quiet
```

*Registry.* Authenticate Docker, replace the repository, use immutable tags and provision pull access on both nodes.

```
image=registry.example.org/ci/hydra-realization-worker:$tag
pull=IfNotPresent
docker image load --input "$archive"
docker image tag "$source_image" "$image"
docker image push "$image"
```

:::table +header
* * Image or mount
  * Worker view
* * Executables
  * `/bin/hydra-realization-worker`, `/bin/nix`, `/bin/nix-store`
* * Image runtime and logical `storeDir`
  * `/nix/store`
* * Host store
  * Read-only at `/host/nix/store`. Both selectors use `daemon?real=/host/nix/store`.
* * Daemon socket directory
  * `/nix/var/nix/daemon-socket`
:::

Provide the exact derivation closure on each eligible daemon or configure the cache below. Identical selectors on different hosts transfer no inputs.

# Prepare the queue and listeners

Use the single-selection `queue.json` from the {ref "named-queue-deployment"}[scheduled queue] before initialization. Require fresh registry and ledger paths, no pending work, one writable history and current launch writers. Omit `realizationEligibility` and `workerLocality` until installation.

Each build charges one shared `jobs` unit and one worker slot. Set limits before initialization. Match `resourceLimits` across authorities, scheduler and gateway `remote.namedQueue`.

:::table +header
* * Concurrent work
  * Minimum `jobs`
* * One evaluation and one build
  * 2 (inherited)
* * One evaluation and two builds
  * 3
* * Two evaluations and two builds
  * 4
:::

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

Retain the pins across restarts. Start separate listeners on the ledger host with admission paused.

```
nix run .#hydra-realization-worker -- --serve-named-authority authority-19.json 192.0.2.2:50075
nix run .#hydra-realization-worker -- --serve-named-authority authority-20.json 192.0.2.2:50076
```

# Install and bind the release

Use one cluster and namespace for Helm, kubectl and the scaler. Set `KUBECONFIG` to one absolute path.

* *Chart 0.6.0.* Require `config.namedAuthority.warmPool: true` on both workers and `warmPool: true` on each authority. `warm` sets initial replicas only.
* *Pod identity.* The [Downward API](https://kubernetes.io/docs/concepts/workloads/pods/downward-api/) supplies `metadata.uid` as `HYDRA_WORKER_INSTANCE`. The worker reads it once at startup. Missing or invalid values prevent serving. Ordinary direct workers omit both variable and warm mode.
* *Release policy.* The override below keeps successful decisions charged. Enable `trustDirectSuccess` only when success establishes quiescence of the whole attempt, including delegated work.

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

## Optional cache and inventory settings

For on-demand staging, extend `values` before installation and inspect the rendering. Replace the URL. Supply one public key per file. Use HTTPS outside a protected test network. The image includes a CA bundle.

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

* *Node trust.* Configure the signer on each daemon. Keep `require-sigs` enabled. Nix can accept content-addressed paths by address alone.
* *Client trust.* `trustedPublicKeys` applies to all scopes on that worker. Include independent dependency keys. Each public key needs a distinct name of ASCII letters, digits, dots, underscores or hyphens, a colon and 32 bytes encoded as padded base64. Exclude secret keys.
* *Client policy.* The chart disables substitution. A cache also clears client substituters and disables negative narinfo caching. Node daemon settings remain independent.

To compare cached inputs, enable staging first. Assign each daemon a {ref "worker-locality-deployment"}[store identifier]. Preserve it across Pod replacement and rotate it on store replacement or restore. Retain these shell variables.

```
store_a=store-a-1
store_b=store-b-1
values+=(--set-string "workers[0].config.footprintScope=$store_a"
         --set-string "workers[1].config.footprintScope=$store_b")
helm template hydra-workers "$chart" -n hydra "${values[@]}"
```

For two always-warm comparison targets append `values+=(--set 'workers[1].warm=true')`, render again and configure both scaler baselines. Otherwise B can scale to zero.

## Install and record the Deployment identities

Verify routes and node selectors. Provision ledger, listeners and scaler separately.

```
helm install hydra-workers "$chart" -n hydra --create-namespace "${values[@]}"
kubectl -n hydra rollout status deployment/hydra-worker-a
kubectl -n hydra get deployments,services
```

Bind the scaler to both Deployment UIDs, including the cold worker. Use their IPv4 Service addresses for dispatch.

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

Verify UIDs and addresses against the release. Supply exactly one absolute executable path for `kubectl` or `k3s`. Update gateway `resultWorkers` from `routed.json`.

## Refresh an enrolled worker
%%%
tag := "warm-worker-refresh"
%%%

Optionally enable the {bpref "executor-directory-command"}[PostgreSQL directory] in `routed.json`. Follow the {ref "executor-operator"}[enrollment steps] with `routed.json` and its configured addresses before admission. For a worker that has never started, supply a distinct initial instance label such as `cold-20` at registration. Keep its Service enrolled so that a grant can wake it. With the same PostgreSQL connection settings, run one {bpref "kubernetes-directory-command"}[observation] for B.

```
nix run .#hydra-scheduler -- directory ./routed.json refresh-kubernetes ./pool.json 20
```

* `ready` reports an observed Pod UID and the configured address. It cannot establish continued readiness or verify Service routing.
* `unavailable` leaves enrollment intact. `disabled` means the role is absent or draining. After an error or conflict inspect the role and repeat the whole observation.

For periodic refresh on NixOS, import `nixos-modules/worker-observer.nix` on the ledger host once per claimant. See `deploy/helm/hydra/README.md` for the timer settings. In one continuous directory history, only explicit registration can {bpref "executor-drain-readback"}[reopen a drained role]. A request that passed the route check before the drain can still reach admission.

Keep the queue activation and Service binding stable. Serialize observations per claimant. Before handoff, stop the timer and service and prevent the previous observer from restarting. The queue, directory and cluster have no joint transaction. The scaler still controls the launch gate.

## Check eligibility and configure input probes

Set `realizationWorkers[].timeoutMs` for staging and verification (default 5000 ms per call). Timeouts can leave outcomes uncertain. Publication and authority calls have separate deadlines.

If policy requires `realizationEligibility`, restore it in `routed.json` before admission. Match both routes and launch scopes. Give the scheduler a readable `metadataStore`. The example assumes the publisher’s directory corresponds to the workers’ HTTP cache. Protect that correspondence and adjust paths and system.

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

Eligibility checks declared output and system before grant. Closure import can still fail. To compare inventories, add both store identifiers by claimant before queue startup.

```
jq --arg a "$store_a" --arg b "$store_b" '
  .realizationEligibility.workers[] |=
    (.footprintScope = ({"19":$a,"20":$b}[.claimant] // error("unknown claimant"))) |
  .workerLocality = {maxOffers:8,timeoutMs:5000}' routed.json > locality.json &&
  mv locality.json routed.json
```

* *Cold B.* A missing required reply preserves the first plan. Probes cannot wake B. A grant can.
* *Both warm.* Set `"baseline":true` on both workers in `pool.json`. Wait for `running` or `activated` on each. If only B has a shared input it can displace A. With `reportAuthority` set to a stable ledger label, check for `phaseAdvice` of `changed` and B in `selections`, then verify the grant separately.
* *Accounting.* Use `perOffer` here. `slot-a` and `slot-b` each allow only one assignment, regardless of `jobs`. The {ref "worker-locality-checks"}[two-job test] permits colocated jobs and compares `perStore`. Missing uncompressed NAR bytes differ from {ref "warm-transfer-checks"}[cache response bytes]. Imports and verification can fail or repeat.

# Start the scaler and admit work
%%%
tag := "start-scaler-deployment"
%%%

Run one continuous scaler on the ledger host with exclusive control of replicas and {bpref "warm-worker-launch-gate"}[launch gates].

:::table +header
* * Boundary
  * Required control
* * Kubernetes
  * Scaler needs `get` and `patch` on both Deployments and namespace `list` on Pods and `replicasets.apps`. Workers need neither list permission.
* * Service selectors
  * Protect `hydra.io/worker`, `hydra.io/claimant` and `hydra.io/autoscale` on Deployments, templates and Pods.
* * Identity
  * Protect [controller references](https://kubernetes.io/docs/concepts/overview/working-with-objects/owners-dependents/) and worker environment. Trust API and admission to preserve bindings and supply current, complete lists. A public UID cannot authenticate callers.
* * Writes
  * Reserve `hydra.io/scale-revision` and `hydra.io/activation` for the scaler. Exclude Helm and other template or replica writers during enrollment.
* * SQLite
  * The Nix app supplies SQLite. Otherwise set `sqlite` or `HYDRA_SCHEDULER_SQLITE`. Invoke directly. Even failed writes must finish before that claimant’s next turn.
:::

Default polling is serial. For independent polling of A and B, set `"parallelism": 2` beside `intervalMs` in `pool.json` before startup. Use a positive integer and retain one process and enrollment for the roster.

```
nix run .#hydra-scheduler -- warm-pool ./pool.json
```

New gates start closed. Existing gates survive restart. Before admission with the original baselines require `activated` or `running` for `"19"` and `cold` for `"20"`.

* *Continuous.* Consecutive roster groups form {bpref "warm-pool-lanes"}[lanes], at most one per worker. Each visits workers in order then sleeps `intervalMs` independently. A failed turn discards that worker’s idle evidence and retries next pass. A blocked call delays its lane. Shared SQLite, API or output can stall all lanes. Drain streams, track JSON by claimant, keep SQLite constraints enabled and retain released assignments.
* *`--once`.* One serial pass regardless of parallelism. Any failed turn fails the pass. Repeated starts lose {bpref "warm-pool-idle"}[idle time]. Enrollment precedes provider reads and can displace a live scaler even on a stale UID error. Use {ref "warm-worker-inspection"}[inspection] and logs for status.

## Check readiness and admission

:::table +header
* * Observation
  * Consequence
* * Lost scale-down reply
  * Recheck Deployment and gate. Desired replicas can be zero without `scaledDown`. `cold` alone cannot establish drain.
* * Zero to one
  * Require current zero counts and an empty Pod list before the write.
* * Ready Deployment
  * Verify a {bpref "kubernetes-activation-readiness"}[Running, Ready Pod] even at startup without an activation label. Each ready observation, including steady service, lists Pods and ReplicaSets in one command with separate API reads.
* * Different Ready Pod under demand
  * Conditionally write and bind the UID from a fresh read. The prior UID remains eligible until gate closure or committed rebinding. Container restart preserves Pod UID.
* * Footprint reply
  * Identifies a store independently of Pod admission. Protect probe and dispatch routes to the same store.
:::

Run the {ref "queue-loops-deployment"}[three scheduler loops] under separate supervision with `routed.json`. Provision gateway and evaluation route separately. If success guarantees whole-attempt quiescence, enable `trustDirectSuccess` on direct evaluator routes and `namedAuthority.trustDirectSuccess` on both workers. Otherwise successes can fill the pool indefinitely.

A grant for `"20"` can activate B. Keep `execute-realizations` retrying the held assignment through endpoint absence. After settlement and idle grace B can return to zero.

The {bpref "warm-pool-commit-safety"}[version check] protects the replica update. The {bpref "kubernetes-warm-worker-scaling"}[adapter] assumes ordered reads and conditional writes. Before changes pause admission, drain attempts, stop the scaler and fence old workers. Preserve templates, configuration, authority routes and outstanding bindings including legacy `daemon` descriptors. The {ref "warm-worker-checks"}[loss scenario] retains the charge when the prior daemon build may still run.

# Inspecting the warm pool
%%%
tag := "warm-worker-inspection"
%%%

Inspect an enrolled pool on the ledger host, even while scaling. Supply absolute SQLite and ledger paths, trusted clients and kubeconfig. Grant Deployment `get` and Pod and ReplicaSet `list`. Inspection itself needs no `patch`.

```
nix run .#hydra-scheduler -- warm-pool ./pool.json --inspect
```

{bpref "warm-pool-inspection"}[Inspection] leaves enrollment, gates and replicas unchanged. It emits one JSON line per `claimant` and `name`, serially in configuration order. A blocked provider delays later rows even with parallel polling.

:::table +header
* * Field
  * Interpretation
* * `epoch`
  * Per-claimant enrollment, independent of scaler liveness
* * `generation`, `charged`
  * Assignment count including releases, and whether any remain held. Read grants to identify work.
* * `admitted`
  * Gate Pod UID or `null` when closed
* * `provider.version`, `provider.desired`
  * Deployment resource version and target (`true` for one replica, `false` for zero). Zero cannot establish drain.
* * `provider.ready`, `provider.serving`
  * Observed readiness and Pod UID. After replacement compare with `admitted` and check the next turn.
* * {bpref "warm-pool-inspection-match"}[`provider.matched`]
  * One desired replica and matching Pod across separate reads. Neither simultaneity nor launch permission follows.
* * `pressure.source`, `pressure.observation`
  * With a rule, source claimant and sample (`clockUsec`, `cpuMilli`, `candidate`) or `null` for unusable or missing data. Candidacy ignores startup and replay checks.
:::

Configuration or ledger errors prevent all output rows. Provider errors yield `provider: null`, diagnostics and exit 1 after the pass. Cold workers and mismatches alone succeed.

# Recover after worker loss
%%%
tag := "worker-loss-deployment"
%%%

* *Fence.* Protect Service routes, fence partitioned listeners and prevent Pod name reuse until all [delayed deletions](https://github.com/kubernetes/kubernetes/blob/v1.36.6/pkg/controller/controller_utils.go#L566-L573) resolve. After rebinding, old-UID claims fail. Earlier dispatches may reach the new Pod. Prior permissions survive.
* *Retry.* Ungranted requests have no dispatch. Keep `execute-realizations` scanning `routed.json` against the original protected ledger and authority. Repeat failed `--once` sweeps. The consumer recovers request, generation, operation, claimant, assignment and descriptor including demand. Preserve launch profile, store and cache across scaler admission of the replacement.
* *Claim.* An empty worker cache can {bpref "named-replacement-bind"}[bind] while permission remains unused. Permission and dispatch reads can race another claim. Preparation may repeat. Submission requires a fresh successful claim. A direct replacement cannot recover a consumed permission. Keep uncertainty charged. RPC failure and missing inputs establish neither unused permission nor daemon termination.

The {ref "warm-jobset-checks"}[browser test] fixes placement and submission order with the derivation provisioned independently on each eligible host. A cold worker inherits host inventory without scheduler discovery. Route `resultWorkers` to matching Services for {bpref "scheduled-worker-result"}[observations]. After contraction the evaluator report can outlive worker availability.

# Replacing a scaler
%%%
tag := "replace-scaler-deployment"
%%%

Stop the scaler. Wait for or fence every lane and child, including blocked commands. Preserve the writable ledger and `hydra_resource_worker_scaler`. Never roll back or reuse an older binary.

Upgrade worker, authority, scaler and schema together offline. Pause admission, drain attempts, account for permissions, resolve old scale requests and deletions (including unmarked workers), stop ledger users and fence prior listeners, workers, writers and delayed commands. Even one surviving pre-enrollment SQLite child could reopen a gate. Take a full backup.

For the old `enabled` schema, even empty, save `upgrade.sql` below. Replace `HISTORY` and both `SCOPE` occurrences with trusted 64-digit lowercase hexadecimal pins from that ledger. Set `db` to its absolute path.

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

Run once. Investigate database, pins and schema on error. Migration closes gates and preserves scope, enrollment counters, grants, charges and launch records. Verify admissions after restart before dispatch.

Enrollment supersedes earlier gate commands only for listed claimants and can commit despite startup failure. On counter conflict identify the active scaler before retrying. Investigate missing or exhausted counters. Never reset them.

# Warming a standby under load
%%%
tag := "warm-pressure-deployment"
%%%

In `pool.json` this optional rule {bpref "warm-pool-pressure-command"}[prewarms] claimant `"20"` on source `"19"` charge and CPU pressure. List only compatible nonbaseline standbys, one rule each. Pressure targets only listed workers. Grants can wake any worker.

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

* *Source.* Bind `expected.worker` to the Deployment name and boot and invocation IDs to the {bpref "systemd-baseline-export"}[meter]. Here require ≥1 second, rounded-up mean ≥800 milli-threads and first reading age ≤5 seconds and last reading age ≤3 seconds at decision. Charge is checked separately. CPU attribution stops at the allocation.
* *Freshness.* Run `nix run .#hydra-scheduler -- warm-pool ./pool.json` continuously. Atomically replace a protected regular file (≤64 KiB) with each pair. Synchronize clocks and keep UTC nondecreasing across restarts. Require `lastAtMs` strictly after scaler startup, usually excluding existing pairs from `--once`.
* *Replay.* Each standby consumes a compatible valid rate’s elapsed endpoint even below threshold or without charge. Overlapping intervals must advance it. Standbys sharing a source can use one interval but checks may see different samples and charges.
* *Logs.* Each successful turn emits one JSON line. With a rule, match `pressure.source` and numeric `pressure.cpuMilli` to the relay by meter, incarnation and `pressure.clockUsec` (elapsed end in microseconds). Equal rates can recur. Zero, low, unavailable, missing, stale or repeated readings yield `null` rate without `clockUsec`. Without a rule there is no pressure field.
* *Effect.* A numeric rate supports warming this turn. Rollout can precede readiness. Later gate reopening needs fresh evidence or a held assignment. Ordinary charge and idle-grace checks still apply. Each worker needs a route, authority and eligible offer. Building requires a grant and guarded claim.

## Supplying a Linux allocation reading

Meter the allocation’s unit. Use `nix-daemon.service` only if its cgroup tree contains the builds and excludes unrelated clients. Pod counters miss host daemon work. Protect `/etc/hydra/primary.json`.

```
{"worker":"hydra-worker-a","unit":"nix-daemon.service","intervalMs":1000}
```

Run `nix run .#hydra-phase-collect -- --baseline /etc/hydra/primary.json` on Linux. The Nix app supplies the pinned `systemctl`. An absolute `systemctl` field takes precedence. A caller of the unwrapped executable can supply `HYDRA_TELEMETRY_SYSTEMCTL`. Configure a positive 32-bit millisecond wait. Compute rates over actual elapsed time.

For one-shot {ref "recording-forecast-deployment"}[placement forecasts], append `--allow-memory-only` after the configuration path. If either CPU counter is missing, the collector requires a final charged-memory reading. CPU remains unknown. A measured decrease still fails. Omit the flag for pressure samples. The listener and relay require measured CPU.

Pin the source worker name and meter independently. Start socket-activated services first. Set `clockId` from `/proc/sys/kernel/random/boot_id`. Read `systemctl show -p InvocationID -p ControlGroup -- nix-daemon.service` for nonzero `incarnation` and cgroup. Set `scope` fields `provider` to `linux-cgroup-v2`, `identity` to the cgroup without leading slash, `domain` to `resourceGroup` and `memoryBasis` to `charged`. Recheck after restart or reboot.

To detect directory replacement with unchanged unit labels, add a {bpref "systemd-baseline-export"}[pin] to the collector configuration for `--baseline` or `--serve-baseline`. Set `pin.stat` to an absolute GNU `stat` executable and `pin.expected` to the independently provisioned meter above. Append `/@BOOT_ID:DEVICE:INODE` to its `scope.identity` using the same boot UUID as `clockId` and the decimal pair from `stat -L --format=%d:%i -- "/sys/fs/cgroup$ControlGroup"`. Use that exact expected meter in the forecast or pressure policy and relay.

Each interval opens the counters anew and retains their handles across the wait. An unavailable epoch or changed pin fails collection even with memory fallback. Provision a new pin and update readers when the meter changes. An old pair can still satisfy the old policy until it expires.

## Delivering readings automatically
%%%
tag := "baseline-delivery"
%%%

Supervise two Linux processes outside the chart. Neither needs Kubernetes credentials. Bind the {bpref "baseline-sampling-task"}[sampler] on private IPv4 with local unit access.

```
nix run .#hydra-phase-collect -- --serve-baseline /etc/hydra/primary.json 10.0.0.12:20075
```

Restrict cleartext gRPC to the relay and protect confidentiality and peer identity. The {bpref "baseline-latest-exchange"}[reader] gets the latest complete interval without unit selection or collection control. Allow wait plus collection time. Failure clears the reading and retries after one second. Bound manager calls separately. Blocking can retain stale readings and delay shutdown.

On the ledger host verify the meter and copy the first rule’s policy into the {bpref "baseline-file-relay"}[relay configuration]. Use the relay and scaler account.

```
umask 077
mkdir -p /var/lib/hydra/meters
jq '{host:"10.0.0.12",port:20075,timeoutMs:2000,intervalMs:500,meter:.pressure[0].meter}' pool.json > relay.json
nix run .#hydra-phase-collect -- --relay-baseline ./relay.json
```

* *Polling.* Positive 32-bit millisecond settings give a two-second deadline and 500 ms wait after each poll. Fit sampling through scaler polling within age limits. JSON reports `published` and, on replacement, `cpuMilli`, `lastAtMs`, `clockUsec` and `intervalUsec`. With `--once` only replacement exits zero.
* *Files.* Check directory ownership and permissions. Require private access, atomic same-directory rename and one writer per destination without aliases. Reserve `.hydra-` plus exactly 32 hexadecimal digits, ignoring case. Each attempt requests 16 random bytes. Concurrent staging names must differ. Stop all directory writers before inspecting abandoned files.
* *Recovery.* Failed source polls and {bpref "baseline-relay-replay"}[repeats] preserve the file. Fresh unconsumed readings remain usable once. Prevent rollback across restarts. Rename alone cannot guarantee crash durability. Malformed or foreign files block publication. On boot or invocation change stop relay and scaler, verify identity independently and restart both with updated pins and a fresh path.

## Publishing from a one-shot collector instead

Disable continuous relay. Configure `primary-meter` with an authenticated fixed read-only SSH command for the packaged collector. After consumer startup repeat serially as its account in its private directory within freshness and persistence limits.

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

Restrict access to trusted reader and writer. Use same-directory replacement only on complete success. Failed refresh preserves ordinary freshness and replay checks. Without usable readings demand and grace still apply.

The {ref "warm-pressure-checks"}[K3s test] meters a dedicated daemon. The {ref "cpu-arbitration-deployment"}[local arbiter] needs separate managed execution boundaries. The scaler cannot pause builds.

# Could the worker pool run on AWS?
%%%
tag := "eks-worker-design"
%%%

{ref "warm-worker-deployment"}[Workload scaling] requests an executor. Host scaling supplies machines on which executors can run. An executor still needs a verified lifetime, compatible store and launch scope, and a protected grant. Multiple coordinators can handle different work concurrently. Their exclusive effects need a current owner at the receiver.

## Host capacity and identity

Keep three observations separate: an accepted capacity request, a discovered host, and an admitted executor. The {bpref "host-capacity-intent"}[capacity intent] names its pool, revision and target. A command to the actuator also carries the holder term. Retain its first receipt across retry. A lost or delayed reply leaves the request uncertain until the actuator reconciles it. Discover an immutable host incarnation, then verify a distinct executor lifetime and its advertised capabilities before registration. A hostname or healthy endpoint alone cannot supply that binding. {ref "executor-directory-interface"}[Executor directory]

* *EKS.* Hydra controls workload replicas. Cluster Autoscaler can increase a node group's capacity when a Pod cannot be scheduled. Give the autoscaler ownership of the node group and keep worker admission with Hydra. A Spot group can supply burst capacity alongside an On-Demand floor. An exact hostname pin in the base worker chart prevents a replacement node from matching. A pool selector allows more candidate Pods and still needs verified store and worker bindings. [Cluster Autoscaler responsibilities](https://docs.aws.amazon.com/eks/latest/best-practices/cas.html)
* *EC2 outside Kubernetes.* Auto Scaling groups can supply capacity and Cloud Map can discover candidates. The Cloud Map revision tracks registration changes and omits health changes. Check the instance's group, incarnation and trusted executor endpoint before using the protected directory. [Cloud Map discovery revision](https://docs.aws.amazon.com/cloud-map/latest/api/API_DiscoverInstancesRevision.html)
* *Provider effects.* An ASG desired-capacity request takes a count and can trigger termination according to the group's policy. It carries no expected-version comparison. Use a protected actuator that serializes exact requests and reconciles uncertain effects before takeover, or isolate effects to immutable group generations. Require a provider fence before the new holder advertises ownership. A read of the database term followed by an independent ASG write leaves delayed effects possible. [SetDesiredCapacity](https://docs.aws.amazon.com/autoscaling/ec2/APIReference/API_SetDesiredCapacity.html)

:::theorem "warm-pool-actuator-owner-history" (parent := "warm-pool-implementation") (uses := "warm-pool-actuator-version") (lean := "Hydra.Controller.WarmPool.Lifecycle.Step, Hydra.Controller.WarmPool.Lifecycle.stale_after_handoff, Hydra.Controller.WarmPool.Lifecycle.stale_after_successor_write")
After handoff, an earlier owner cannot reserve a write through any sequence of successful reservations, acknowledgments or later handoffs. Immediately after a successor's acknowledgment, the successor can recover its exact receipt and the predecessor's write is still refused. The actuator must separately account for requests already submitted to the provider and keep receipts promised beyond that observation.
:::

## Retirement, replan, and takeover

For a host that never joins, keep the exact capacity intent and any reservation recoverable after a lost reply. An executor can use the original unused reservation only if it matches its claimant, store and launch binding. Otherwise, fence and retire that reservation before granting a replacement. Delay the old host's registration across that retirement. Its arrival must confer no launch permission. The {bpref "superseded-host-capacity"}[capacity comparison] refuses stale membership. The reservation authority supplies the proof that its old permission is unused or can no longer be consumed.

For planned removal, close admission and take responsibility for every evaluation and build on the incarnation, including outstanding starts and delegated processes. Keep exact settlement available to the original actor. Release charges only after unused retirement or evidence of whole-attempt quiescence. A separate launch fence is required when drain must prevent new starts immediately while keeping settlement available.

For Spot, test reclamation with no warning as well as orderly draining. Lifecycle notifications are best effort. A termination hook can give an ordinary scale-in a bounded wait, and a Spot interruption can occur before the hook completes. Keep the original charge while work may survive, including work delegated to another process or host. Replan through the protected claim and staging contracts after verified retirement. Recover the original input closure and publish only from the attributed result. [Termination and lifecycle limits](https://docs.aws.amazon.com/autoscaling/ec2/userguide/gracefully-handle-instance-termination.html) · [Auto Scaling events](https://docs.aws.amazon.com/eventbridge/latest/ref/events-ref-autoscaling.html)

Nominate a replacement coordinator independently of granting authority. Fence or reconcile the old holder's external effects before transferring the {bpref "managed-warm-holder-transfer"}[exact holder term] on the protected writer. Recover a lost transfer reply by readback and require every exclusive effect receiver to confirm the successor before advertising it. Preserve committed receipts and let valid assignments remain available to the admitted worker. Reject new effects from stale coordinator commands at each receiver. The current holder adapter protects ledger writes for one claimant and preserves a charged actor. Fencing the sender of a delayed worker command and permitting a cold reservation to wake its first executor are separate obligations.

## What the example profiles can consume

* `nixos-ha`, `managed`, and `eks` run `hydra-web --reconcile CONFIG` with fixed evaluation and realization hosts, using `hydra-evaluator-worker CONFIG HOST:PORT` and `hydra-realization-worker CONFIG HOST:PORT`. They can reuse the existing PostgreSQL execution boundaries. Give the first two an EC2 host actuator and give the EKS profile separately scheduled workers with verified registration. Executor and coordinator replacement each require their own deployment path.
* `eks-fleet` uses the pinned SQLite queue, `hydra-scheduler warm-pool CONFIG`, named worker authority and a HiGHS planner. Scaling workload Pods can drive an EKS node group including a Spot burst pool. A zero-builder setting still needs safe recovery for a requested host that never joins. This profile still has one coordinator.
  * The direct Pod calls the named authority. The `hydra-realization-worker --serve-named-authority` server constructs the authority from a `named-sqlite` ledger with durable launches. A PostgreSQL-backed elastic deployment needs a real worker path that preserves {bpref "worker-execution-refinement"}[the same one-time permission, revocation and settlement observations]. The managed PostgreSQL worker supplies related operations for a different execution boundary.
* On the design branch, `hydra-scheduler-postgres install-managed-host CONFIG`, `inspect-managed-host CONFIG` and `reconcile-managed-host CONFIG VERSION --once` manage one local systemd execution boundary. Since `c9f42bda0`, `transfer-managed-host CONFIG VERSION NEXT_HOLDER` and `confirm-managed-host CONFIG VERSION NEXT_HOLDER` expose operator-issued term transfer and readback for that fixed host. The PostgreSQL Kubernetes review adds `provision-warm-pool`, `warm-pool`, `refresh-warm-worker` and `install-managed-warm-held`. A plain EC2 actuator and automatic coordinator election and promotion remain open. [PostgreSQL review branch](https://github.com/ConnorBaker/hydra/tree/vibe-coding/eks-warm-postgres-upstream)

The AWS examples own their full configuration hashes, volume layout and installer access tunnel. The shared planner contract should accept an endpoint resolved by its transport adapter. The current gRPC configuration accepts numeric IPv4 or `localhost`, so the EKS installer supplies the planner Service IP. Schedule fresh work after changing that endpoint and recover an already committed grant independently of the address.

See {ref "completion-checklist"}[managed-cloud acceptance] for the required failures across all profiles.
