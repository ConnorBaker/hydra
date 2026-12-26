import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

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

Optionally enable the {bpref "direct-gateway-placement"}[PostgreSQL directory] in `routed.json`. Follow the {ref "executor-operator"}[enrollment steps] with `routed.json` and its configured addresses before admission. For a worker that has never started, supply a distinct initial instance label such as `cold-20` at registration. Keep its Service enrolled so that a grant can wake it. With the same PostgreSQL connection settings, run one {bpref "direct-gateway-placement"}[observation] for B.

```
nix run .#hydra-scheduler -- directory ./routed.json refresh-kubernetes ./pool.json 20
```

* `ready` reports an observed Pod UID and the configured address. It cannot establish continued readiness or verify Service routing.
* `unavailable` leaves enrollment intact. `disabled` means the role is absent or draining. After an error or conflict inspect the role and repeat the whole observation.

For periodic refresh on NixOS, import `nixos-modules/worker-observer.nix` on the ledger host once per claimant. See `deploy/helm/hydra/README.md` for the timer settings. In one continuous directory history, only explicit registration can {bpref "fixed-executor-admission"}[reopen a drained role]. A request that passed the route check before the drain can still reach admission.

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

Run one continuous scaler on the ledger host with exclusive control of replicas and {bpref "warm-pool-controller"}[launch gates].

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

* *Continuous.* Consecutive roster groups form {bpref "warm-pool-pressure-evidence"}[lanes], at most one per worker. Each visits workers in order then sleeps `intervalMs` independently. A failed turn discards that worker’s idle evidence and retries next pass. A blocked call delays its lane. Shared SQLite, API or output can stall all lanes. Drain streams, track JSON by claimant, keep SQLite constraints enabled and retain released assignments.
* *`--once`.* One serial pass regardless of parallelism. Any failed turn fails the pass. Repeated starts lose {bpref "warm-pool-turns"}[idle time]. Enrollment precedes provider reads and can displace a live scaler even on a stale UID error. Use {ref "warm-worker-inspection"}[inspection] and logs for status.

## Check readiness and admission

:::table +header
* * Observation
  * Consequence
* * Lost scale-down reply
  * Recheck Deployment and gate. Desired replicas can be zero without `scaledDown`. `cold` alone cannot establish drain.
* * Zero to one
  * Require current zero counts and an empty Pod list before the write.
* * Ready Deployment
  * Verify a {bpref "warm-pool-turns"}[Running, Ready Pod] even at startup without an activation label. Each ready observation, including steady service, lists Pods and ReplicaSets in one command with separate API reads.
* * Different Ready Pod under demand
  * Conditionally write and bind the UID from a fresh read. The prior UID remains eligible until gate closure or committed rebinding. Container restart preserves Pod UID.
* * Footprint reply
  * Identifies a store independently of Pod admission. Protect probe and dispatch routes to the same store.
:::

Run the {ref "queue-loops-deployment"}[three scheduler loops] under separate supervision with `routed.json`. Provision gateway and evaluation route separately. If success guarantees whole-attempt quiescence, enable `trustDirectSuccess` on direct evaluator routes and `namedAuthority.trustDirectSuccess` on both workers. Otherwise successes can fill the pool indefinitely.

A grant for `"20"` can activate B. Keep `execute-realizations` retrying the held assignment through endpoint absence. After settlement and idle grace B can return to zero.

The {bpref "warm-pool-turns"}[version check] protects the replica update. The {bpref "warm-pool-controller"}[adapter] assumes ordered reads and conditional writes. Before changes pause admission, drain attempts, stop the scaler and fence old workers. Preserve templates, configuration, authority routes and outstanding bindings including legacy `daemon` descriptors. The {ref "warm-worker-checks"}[loss scenario] retains the charge when the prior daemon build may still run.

# Inspecting the warm pool
%%%
tag := "warm-worker-inspection"
%%%

Inspect an enrolled pool on the ledger host, even while scaling. Supply absolute SQLite and ledger paths, trusted clients and kubeconfig. Grant Deployment `get` and Pod and ReplicaSet `list`. Inspection itself needs no `patch`.

```
nix run .#hydra-scheduler -- warm-pool ./pool.json --inspect
```

{bpref "warm-pool-controller"}[Inspection] leaves enrollment, gates and replicas unchanged. It emits one JSON line per `claimant` and `name`, serially in configuration order. A blocked provider delays later rows even with parallel polling.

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
* *Claim.* An empty worker cache can {bpref "named-authority-exchange"}[bind] while permission remains unused. Permission and dispatch reads can race another claim. Preparation may repeat. Submission requires a fresh successful claim. A direct replacement cannot recover a consumed permission. Keep uncertainty charged. RPC failure and missing inputs establish neither unused permission nor daemon termination.

The {ref "warm-jobset-checks"}[browser test] fixes placement and submission order with the derivation provisioned independently on each eligible host. A cold worker inherits host inventory without scheduler discovery. Route `resultWorkers` to matching Services for {bpref "scheduled-evaluator-selection"}[observations]. After contraction the evaluator report can outlive worker availability.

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

In `pool.json` this optional rule {bpref "warm-pool-pressure-evidence"}[prewarms] claimant `"20"` on source `"19"` charge and CPU pressure. List only compatible nonbaseline standbys, one rule each. Pressure targets only listed workers. Grants can wake any worker.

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

* *Source.* Bind `expected.worker` to the Deployment name and boot and invocation IDs to the {bpref "warm-pool-pressure-evidence"}[meter]. Here require ≥1 second, rounded-up mean ≥800 milli-threads and first reading age ≤5 seconds and last reading age ≤3 seconds at decision. Charge is checked separately. CPU attribution stops at the allocation.
* *Freshness.* Run `nix run .#hydra-scheduler -- warm-pool ./pool.json` continuously. Atomically replace a protected regular file (≤64 KiB) with each pair. Synchronize clocks and keep UTC nondecreasing across restarts. Require `lastAtMs` strictly after scaler startup, usually excluding existing pairs from `--once`.
* *Replay.* Each standby consumes a compatible valid rate’s elapsed endpoint even below threshold or without charge. Overlapping intervals must advance it. Standbys sharing a source can use one interval but checks may see different samples and charges.
* *Logs.* Each successful turn emits one JSON line. With a rule, match `pressure.source` and numeric `pressure.cpuMilli` to the relay by meter, incarnation and `pressure.clockUsec` (elapsed end in microseconds). Equal rates can recur. Zero, low, unavailable, missing, stale or repeated readings yield `null` rate without `clockUsec`. Without a rule there is no pressure field.
* *Effect.* A numeric rate supports warming this turn. Rollout can precede readiness. Later gate reopening needs fresh evidence or a held assignment. Ordinary charge and idle-grace checks still apply. Each worker needs a route, authority and eligible offer. Building requires a grant and guarded claim.

## Supplying a Linux allocation reading

Meter the allocation’s unit. Use `nix-daemon.service` only if its cgroup tree contains the builds and excludes unrelated clients. Pod counters miss host daemon work. Protect `/etc/hydra/primary.json`.

```
{"worker":"hydra-worker-a","unit":"nix-daemon.service","intervalMs":1000}
```

Run `nix run .#hydra-phase-collect -- --baseline /etc/hydra/primary.json` on Linux. The Nix app supplies `systemctl`. An absolute `systemctl` field takes precedence. A caller of the unwrapped executable can supply `HYDRA_TELEMETRY_SYSTEMCTL`. Configure a positive 32-bit millisecond wait. Compute rates over actual elapsed time.

For one-shot {ref "recording-forecast-deployment"}[placement forecasts], append `--allow-memory-only` after the configuration path. If either CPU counter is missing, the collector requires a final charged-memory reading. CPU remains unknown. A measured decrease still fails. Omit the flag for pressure samples. The listener and relay require measured CPU.

Pin the source worker name and meter independently. Start socket-activated services first. Set `clockId` from `/proc/sys/kernel/random/boot_id`. Read `systemctl show -p InvocationID -p ControlGroup -- nix-daemon.service` for nonzero `incarnation` and cgroup. Set `scope` fields `provider` to `linux-cgroup-v2`, `identity` to the cgroup without leading slash, `domain` to `resourceGroup` and `memoryBasis` to `charged`. Recheck after restart or reboot.

To detect directory replacement with unchanged unit labels, add a {bpref "warm-pool-pressure-evidence"}[pin] to the collector configuration for `--baseline` or `--serve-baseline`. Set `pin.stat` to an absolute GNU `stat` executable and `pin.expected` to the independently provisioned meter above. Append `/@BOOT_ID:DEVICE:INODE` to its `scope.identity` using the same boot UUID as `clockId` and the decimal pair from `stat -L --format=%d:%i -- "/sys/fs/cgroup$ControlGroup"`. Use that exact expected meter in the forecast or pressure policy and relay.

Each interval opens the counters anew and retains their handles across the wait. An unavailable epoch or changed pin fails collection even with memory fallback. Provision a new pin and update readers when the meter changes. An old pair can still satisfy the old policy until it expires.

## Delivering readings automatically
%%%
tag := "baseline-delivery"
%%%

Supervise two Linux processes outside the chart. Neither needs Kubernetes credentials. Bind the {bpref "warm-pool-pressure-evidence"}[sampler] on private IPv4 with local unit access.

```
nix run .#hydra-phase-collect -- --serve-baseline /etc/hydra/primary.json 10.0.0.12:20075
```

Restrict cleartext gRPC to the relay and protect confidentiality and peer identity. The {bpref "warm-pool-pressure-evidence"}[reader] gets the latest complete interval without unit selection or collection control. Allow wait plus collection time. Failure clears the reading and retries after one second. Bound manager calls separately. Blocking can retain stale readings and delay shutdown.

On the ledger host verify the meter and copy the first rule’s policy into the {bpref "warm-pool-pressure-evidence"}[relay configuration]. Use the relay and scaler account.

```
umask 077
mkdir -p /var/lib/hydra/meters
jq '{host:"10.0.0.12",port:20075,timeoutMs:2000,intervalMs:500,meter:.pressure[0].meter}' pool.json > relay.json
nix run .#hydra-phase-collect -- --relay-baseline ./relay.json
```

* *Polling.* Positive 32-bit millisecond settings give a two-second deadline and 500 ms wait after each poll. Fit sampling through scaler polling within age limits. JSON reports `published` and, on replacement, `cpuMilli`, `lastAtMs`, `clockUsec` and `intervalUsec`. With `--once` only replacement exits zero.
* *Files.* Check directory ownership and permissions. Require private access, atomic same-directory rename and one writer per destination without aliases. Reserve `.hydra-` plus exactly 32 hexadecimal digits, ignoring case. Each attempt requests 16 random bytes. Concurrent staging names must differ. Stop all directory writers before inspecting abandoned files.
* *Recovery.* Failed source polls and {bpref "warm-pool-pressure-evidence"}[repeats] preserve the file. Fresh unconsumed readings remain usable once. Prevent rollback across restarts. Rename alone cannot guarantee crash durability. Malformed or foreign files block publication. On boot or invocation change stop relay and scaler, verify identity independently and restart both with updated pins and a fresh path.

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

The AWS design still needs {ref "completion-checklist"}[hosted acceptance]. Keep one public origin behind an [Application Load Balancer](https://docs.aws.amazon.com/eks/latest/userguide/aws-load-balancer-controller.html) and dispatch privately to the selected worker.

## Register and reconcile a PostgreSQL host group
%%%
tag := "postgres-host-group-operator"
%%%

`hydra-scheduler-postgres` manages systemd or fixed-host warm pools with five subcommands sharing one strict JSON schema (`GroupHostConfig`):

* `inspect-managed-host-group CONFIG` — read-only inspection reporting every member's launch gate, route probe, directory state (`directoryHost`, `directoryPort`, `directoryWorker`, `directoryRevision`), `blockingReasons`, `pulse`, and a single-statement PostgreSQL `demand` snapshot (`selected`, `pending`, `unreserved`, `charged`, `singleStatementSnapshot`) covering selected requests not yet reserved. The `demand` object is internally consistent at one SQL statement snapshot; `pulse`, member gates, directory entries, and live `RouteCheck` probes are separate point observations and may reflect concurrent reservations between reads.
* `reconcile-managed-host-group CONFIG --once` — single elected reconciliation pass that probes all members concurrently before acquiring `WarmPool.Postgres.Managed.Election` (so slow or unreachable peers whose timeout exceeds `quietMs` never expire an acquired epoch), rechecks pre-election `(admitted, generation, directoryRevision)` before reopening, applies SQL-only gate/directory decisions under election, and classifies outcomes as `reconciled`, `not_elected` (`election_missed`), `known_refusal`, `uncertain_gate_write`, or `unadvertised_open_gate`.
* `register-managed-host-group CONFIG CLAIMANT INVOCATION [--no-advertise] [--once]` — explicit bootstrap and post-drain worker registration under `WarmPool.Postgres.Managed.Election`. Captures pre-probe `(admitted, generation, directoryRevision, directoryWorker)`, refuses held or differently-admitted idle gates (even with `allowReopen: true`), rejects `drainRequested: true` and stale or misrouted `expectedWorker` invocations, rechecks state stability and re-verifies the live route under election before reopening a closed gate, advances `directoryRevision` when advertising the newly registered worker, and reports `outcomeClass: "unadvertised_open_gate"` when the gate is open without a matching directory advertisement (for example under `--no-advertise`). On fleets provisioned with `workerActivationBarrier: true`, a newly opened advertised gate reports `outcomeClass: "pending_activation"` until activated explicitly.
* `activate-managed-host-group CONFIG (--binding BINDING_FILE | CLAIMANT INVOCATION HOST PORT GENERATION DIRECTORY_REVISION ACTIVATION_TOKEN) [--once]` — atomically activates one exact off-host `ActivationBinding` on a fleet provisioned with `workerActivationBarrier: true`. On fresh activation it verifies that the gate is open to `actor`, `directory.roles` matches `(actor, host, port, revision)` and is not draining, `grantCount == generation`, and `activation_token` matches the current opening, returning `replayed: false`. After a lost activation reply, replaying the exact retained binding returns `replayed: true` with `activatedGeneration` and `currentGeneration` even if queued demand has subsequently advanced `generation`, while performing zero writes. Every gate closure or actor change invalidates the prior token (including close and reopen with zero grants, the same actor, and an unchanged directory revision). Non-barrier fleets and mismatched `workerActivationBarrier` settings refuse explicitly before writes.
* `drain-managed-host-group CONFIG CLAIMANT [--once]` — targeted single-member idle drain under election without probing peer workers, closing an unheld gate even when another peer is powered off or unreachable. Refuses held slots, mismatched `expectedWorker`, and disabled `allowDrain` with `[known_refusal]`.
* `recover-prejoin-managed-host CONFIG CLAIMANT (--host-termination PROVIDER INSTANCE PROOF | --never-admitted) [FALLBACK_CLAIMANT]` — atomically retires all unclaimed held grants for `claimant` in one PostgreSQL transaction under election (rechecking `warm_fleet.epoch`), rolling back all writes if any grant has a `claimed` or `retired-claimed` launch (H11). Each recovery commits an immutable incident record in `hydra_resource_reserved.prejoin_incidents` keyed by `(claimant, mode, evidence)` alongside `prejoin_recoveries` and any idle gate close observed for that incident. Replaying an existing incident reconciles and returns only that incident's recorded operations (`replayed: true`, `closedIdleGate: false`) without scanning current holds or closing a later replacement gate; genuinely new incidents require distinct evidence, and conflicting mode or `neverAdmitted` values are refused. For cross-version upgrades where legacy `prejoin_recoveries` rows exist without a corresponding `prejoin_incidents` row, the replay guard refuses conflicting modes against those legacy rows and migrates an exact `(claimant, mode, evidence)` match into `prejoin_incidents` (`observed_worker = NULL`, `closed_idle_gate = false`), replaying immediately without closing any live replacement worker gate or touching subsequent held grants. `--never-admitted` requires `warm_worker_admissions` to exist (rejecting older schemas where unadvertised admissions cannot be ruled out) and checks inside that transaction that the gate is closed with no current or prior worker admission, no executor directory history (`revision == 0`), and zero `claimed` or `retired-claimed` launches.

*Receipt and roster recovery after lost stdout or controller replacement.* `hydra-managed-warm-setup-postgres` writes precommitted intents pinning each database's `(db, system_identifier, pg_database.oid)` identity (`DbIdentity` alongside top-level `srcOid`, `ledOid`, and `manOid` for `source`, `ledger`, and `managed`) to `hydra_installation_intent.precommitted` before provisioning and records immutable installation receipts in `hydra_resource_reserved.installation_receipts` before printing stdout. After lost stdout or controller disk replacement when the receipt table was committed, recover the exact JSON receipt read-only with `--recover-receipt CONFIG [--verify-journal]` (for fresh `setup`) or `--recover-attach-receipt CONFIG [--verify-journal]` (for `--attach-group`); committed receipt recovery and logical backup restore run before precommit checks and remain independent of `oid`. If a crash occurred before receipt persistence, inspect read-only with `--inspect-installation CONFIG [--verify-journal]` or `--inspect-attach-installation CONFIG [--verify-journal]` and resume idempotently with `--continue-setup CONFIG [--verify-journal]` or `--continue-attach-group CONFIG [--verify-journal]` only when a matching precommitted intent and unchanged `(db, sysId, oid)` identities exist; uncommitted same-name `createdb` replacements are rejected before writes while physical streaming-replication failover preserves `(db, sysId, oid)`. Legacy precommitted intents lacking `srcOid`, `ledOid`, or `manOid` require an existing matching `hydra_installation_intent.precommitted` row on that database and refuse uninitialized targets before writes. Passing `--verify-journal` checks the live evaluator journal authority predictively on `--inspect-*` and `--continue-*`. Continuing `installGroup` installs `report_policy_history` and its `retain_policy_history` trigger idempotently, and `verifiedGroup` checks both the trigger and destination `group_migrations` table; leased controlled intake is refused before writing because `controllerTerm` is not persisted in precommitted intent. Partial `hydra_*` schemas without a matching precommitted intent or receipt are refused and must not be adopted. For evaluator roster cursors, `--install-roster` is idempotent on matching configuration and never resets an existing cursor.

Minimal configuration (omitted `drainRequested` defaults to `false`, `quietMs` to `1000` ms, `allowDrain` to `true`, and `allowReopen` to `true`; `timeoutMs` and `expectedWorker` are optional; decode errors report indexed `members[i]: <field>` paths):

```
{
  "postgres": {
    "serviceFile": "/etc/hydra/pg_service.conf",
    "service": "hydra-managed"
  },
  "history": "000102030405060708090a0b0c0d0e0f",
  "wireHistory": "00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff",
  "scope": "ffeeddccbbaa99887766554433221100ffeeddccbbaa99887766554433221100",
  "pool": "warm-hosts",
  "resourceLimits": [{ "name": "cpu", "maximum": 1 }],
  "claimants": ["19"],
  "members": [
    {
      "claimant": "19",
      "host": "192.0.2.10",
      "port": 50070,
      "expectedWorker": "worker-19-boot-1"
    }
  ]
}
```

:::table +header
* * Field or diagnostic
  * Meaning
* * `routeReachable`
  * Whether the `RouteCheck` gRPC probe reached the configured `host:port` within `timeoutMs`.
* * `live`
  * The confirmed `WorkerInstance` returned by `RouteCheck`, or `null` when unreachable or mismatched against `expectedWorker`.
* * `admitted`
  * The `WorkerInstance` currently bound to the claimant's launch gate, or `null` when closed.
* * `held`
  * Whether an unreleased assignment charge currently holds the slot (prevents closing or replacing the worker).
* * `directoryMatches`
  * Whether the executor directory contains a non-draining entry matching the configured route and admitted `WorkerInstance`.
* * `readyForLaunch`
  * True iff `blockingReasons` is empty (unheld, not draining, reachable, `expectedWorker` confirmed if set, admitted equals `live`, and directory matches).
* * `blockingReasons`
  * Exact list of `HostBlockingReason` entries (`slotHeld`, `drainRequested`, `routeUnreachable`, `gateClosed`, `reopenDisabled`, `instanceMismatch`, `directoryMissing`, `directoryDraining`, `directoryRouteMismatch`, `directoryInstanceMismatch`, `expectedWorkerUnconfirmed`, `telemetryUnavailable`, `resourceThresholdExceeded`, `activationPending`).
* * `workerActivationBarrier`
  * Optional opt-in boolean (requires `groupedManaged` and `scalerElection` at setup) creating `hydra_resource_reserved.warm_worker_activations`, its invalidation and `AFTER INSERT` seeding triggers, and the `guard_activation_barrier` grant trigger so grants, `Start` claims, and `queryGroupRouteStatuses` stay fenced (`.disabled` / `.reservationRefused` / `.refused`) until explicit `activate-managed-host-group`. Incomplete barrier schemas (for example missing an enabled `guard_activation_barrier` trigger) are rejected before writes with `[known_refusal] incomplete workerActivationBarrier schema`. On `--attach-group`, an explicit `workerActivationBarrier` mismatch in either direction is refused read-only before any precommit or DDL write, while omitting the field inherits the existing group setting. Inspection emits `activationRequired`, `activated`, `activationToken`, and `activationBinding` (preserving `directoryHost`, `directoryPort`, `directoryRevision`, and `directoryWorker` for cold peers), and flags unactivated open gates with `activationPending`.
* * `waitClosed`
  * Reconciliation action returned when a gate is closed or mismatched and cannot safely reopen (for example, unconfirmed `live` or `allowReopen = false`).
* * `not_elected`
  * Refusal emitted when another claimant/invocation holds the `WarmPool.Postgres.Managed.Election` lease; the non-elected caller performs no gate or directory writes.
:::

*Ownership and arbitration.* Exactly one active elected `(claimant, invocation)` owns gate transitions and directory updates for a `GroupHostConfig`. Competing reconcilers observe `not_elected` and make no mutations. Setting `expectedWorker` on a member restricts probing to that exact `WorkerInstance`: a different responding instance fails closed with `expectedWorkerUnconfirmed` rather than reopening the gate.

*First boot (`directoryRevision` `0 -> 1`).* Provision the PostgreSQL pool and start the worker listener with its fresh `HYDRA_WORKER_INSTANCE`. Run `register-managed-host-group CONFIG CLAIMANT INVOCATION --once` (or `reconcile-managed-host-group` with `expectedWorker` set to that instance). The elected controller verifies `RouteCheck`, reopens the closed gate, and publishes the directory entry, advancing `directoryRevision` from `0` to `1`.

*Drained diskless replacement (`directoryRevision` `1 -> 2`).* Set `drainRequested: true` on the member and run `reconcile-managed-host-group` until `held` is `false` and `admitted` is `null` (wait for any held work to settle; held slots block closing and replacement). Replace the diskless worker host, update `expectedWorker` (or omit it for `register-managed-host-group`), set `drainRequested: false`, and run `register-managed-host-group CONFIG CLAIMANT INVOCATION --once`. The controller challenges the replacement, reopens the gate, and updates the directory entry, advancing `directoryRevision` from `1` to `2`.

*Grouped scheduler shutdown and I/O bounds.* `schedule-managed-warm-group` and `schedule-managed-warm-shared-group` (and `hydra-evaluation-reconciler-postgres --poll-roster`) run serial passes under `SIGINT`/`SIGTERM` signal waiters, exiting immediately during the inter-pass wait or as soon as an in-flight pass returns, and calling `Hydra.Sql.Postgres.closePool` in a `finally` block so pooled `libpq` sessions terminate cleanly (compatible with systemd `KillMode=mixed` as well as process-only `SIGTERM`). Order systemd polling units after static network address units and local database proxies so host teardown does not sever active sockets mid-pass. With stock `psql`, SQL runs in-process over pooled `libpq` connections without spawning child `psql` processes, with bounded connection establishment (`connect_timeout = 5` s; stalled TLS handshakes report `"PostgreSQL connection failed for configured libpq service: timeout expired"`), TCP keepalives (`keepalives_idle = 5` s, `keepalives_interval = 2` s, `keepalives_count = 3`), and `tcp_user_timeout = 15000` ms so blackholed or rebooting database peers fail within 15 seconds while healthy servers acknowledging packets remain unaffected. Waiting on a live PostgreSQL relation or row lock over a healthy TCP session is distinct from a dead peer: do not set global `statement_timeout` or `lock_timeout` on production service files or infer pass completion from exit code `0` alone. Worker `RouteCheck`/dispatch (`timeoutMs` default `5000` ms) and `RemotePlanner` (`timeoutMs` default `10000` ms, at most `60000` ms) calls are likewise deadline-bounded. Stopping or killing a scheduler rolls back any uncommitted PostgreSQL transaction, retains committed slot charges in the ledger, and is never a remote worker barrier or evidence of worker death: already-dispatched worker preflight or Nix processes continue within the worker service group until they finish or drain. Likewise, after a severed network path, client exit or systemd `inactive` status does not prove server-side PostgreSQL backend or lock release: confirm backend quiescence via `pg_stat_activity` or a clean follow-up `--once` cursor read before treating the peer as gone.

*Optimistic contention diagnostics.* When multiple grouped schedulers race over pending demand, post-reservation rechecks (`guardGrant`) can refuse the losing controller without creating duplicate grants. Poller logs classify these retries via `RegistrationAdmission.isOptimisticContention` as `optimistic contention (retrying next pass)` while preserving the pending state for the next pass. For one-shot `schedule-managed-warm-shared-group --once` callers racing concurrently, `(1,0)`, `(0,1)`, or `(1,1)` exit pairs with `optimistic contention: registration authorization changed after reservation` can occur even when every expected grant was durably committed before the losing post-check; automation observing that diagnostic must execute one follow-up `--once` pass, which is an idempotent no-op when all pending demand is already granted. When two reconcilers race over the same report checkpoint, `--visit-roster` preserves `visit failed (advanced|superseded): <cause>` verbatim; `--poll-roster` classifies `stale or unauthorized checkpoint` and `changed pending selection` as `optimistic checkpoint contention (<status>; peer committed verified child <request>:<generation>): <cause>` only when a read-only `Successor.Observation.inspectAnyGroup` lookup independently verifies a committed child, leaving real mismatches and unverified failures as `visit failed (...)`. Similarly, `changed held placement` distinguishes concurrent release (`(already released concurrently)`) and takeover (`(superseded by higher assignment)`) from other placement changes. To investigate a worker that remains `cold`, inspect the trigger with `inspect-assignment-managed-warm-group`: `"missing grouped realization for trigger"` indicates a missing eligible child, `assignments: []` indicates an ungranted or refused reservation, and `held: true` with a `cold` scaler indicates a scaler-side activation issue rather than an admission refusal.

*Grouped successor settlement and predecessor retirement.* After an assignment-1 evaluation successor delivers its selected child, terminal child completion and parent evaluation settlement remain separate obligations. Operators configure polling with the structured `"managedSuccessorPolicy": { "repair": Bool, "autoSelect": Bool, "autoSettle": Bool }` object (replacing the legacy `"managedSuccessorPolling"` mode strings); setting `autoSettle: false` leaves predecessor and successor settlement explicit, and operators or automation can settle and retire independently via `hydra-evaluation-reconciler-postgres`:

* `--settle-grouped-successor CONFIG TOKEN` — settles a completed, delivered assignment-1 evaluation and releases only assignment 1's hold, preserving the frozen predecessor prefix, ticket, and child. Idempotent on replay and never releases on RPC timeout. When no selection ticket exists (`missing selected output`, or `invalid successor prefix` with no matching job), releasing the terminal non-delivery marks the parent request `failed` with zero children or builds and does not certify prefix agreement between predecessor and replacement; when a replacement does emit the selected job after a prefix mismatch, settlement remains refused and both holds stay retained.
* `--retire-grouped-predecessor CONFIG TOKEN (--predecessor-quiescent | --host-termination PROVIDER INSTANCE PROOF | --termination-evidence RAW)` — records immutable evidence in `hydra_resource_reserved.predecessor_retirements` and releases assignment 0's hold only after authoritative journal quiescence/fence verification or explicit external termination attestation. A positive terminal successor journal or RPC timeout is never accepted as predecessor death evidence.
* `"managedSuccessorPolicy": { "repair": true, "autoSelect": true, "autoSettle": true }` — opt-in policy that automatically settles a delivered assignment-1 successor once it seals and is quiescent, independently of assignment-0 predecessor retirement.

When a newly admitted evaluation grant sits behind an earlier held window before its first `Start`, grouped reconciliation defers report lookup (`pending`, exit `0`) when the reachable evaluator reports `.unknownAttempt` at frontier `0` with no checkpointed reports or terminal marker, instead of treating that pre-`Start` state as transport loss. Automatic in-flight successor reservation (`autoSelect`) likewise requires an existing open `report_cursor` row (`0 ≤ frontier ≤ 256`).

*Registration-v2 fresh-history boundary.* `registration-v2` and `scheduled-trigger-group-v2` establish a fresh-history installation boundary. Pre-`registration-v2` bound histories (`registration-v1` or `managedSuccessorPolling`) fail closed read-only (`missing bound scheduler roster`) without mutating saved scopes, grants, or cursors; drain and retire them on their original client stream rather than rewriting registration streams or trigger cursors in place. If an existing `registration-v1` stream carries an assignment-1 successor transfer that sealed with no selection ticket (`missing selected output` or a changed prefix without a matching job), retire assignment 0 via `--retire-grouped-predecessor` once predecessor quiescence or external termination is verified, and never manufacture a synthetic `successor_selection` ticket, edit `recoverable_requests`, `slot_grants`, or journal rows, or rewrite the stream to `registration-v2`. Because a no-ticket transfer registers zero children and holds zero realization capacity, drain all delivered realizations on that `registration-v1` history and treat the retained assignment-1 evaluator slot hold as consumed capacity on the legacy evaluator pool (provisioning `evaluationResourceLimits` headroom if needed while draining) until the drained history is retired in favor of a fresh `registration-v2` installation, where no-ticket terminal non-deliveries settle natively.

*Growing a shared execution group.* Grouped pools accept `1 ≤ placements.size` (`groupedManaged: true` covers single-worker and multi-worker fleets uniformly). `hydra-managed-warm-setup-postgres --expand-group CONFIG` is the sole online fleet expansion command (both `WarmPool.Postgres.Managed.expandRoster` and `--expand-roster` have been removed; `WarmPool.Postgres.expandClaimants` remains the pure validation helper). It supports both adding claimants and limit-only increases, coordinating destination binding, non-decreasing resource limits, fleet roster, `held_cursor`, `registration_cursor`, re-encoded `proposal_enrollment` caller scopes, each lane's `report_policy` (retaining prior policies in each evaluator ledger's `report_policy_history`, never on the trigger registry database), and optional `trigger_cursor` (rewriting policy strings recursively inside nested cursor scopes), recording progress in `group_migrations` so interrupted transitions resume idempotently without re-incrementing `epoch` or `pulse` (even when `oldBinding == newBinding`) and stale old-roster schedulers fail closed. On fleets with `workerActivationBarrier: true`, expansion verifies the barrier schema is complete before mutating `managed` and seeds `warm_worker_activations` rows for newly added claimants unactivated (`opening_seq = 0`, `activated = false`) both via the `seed_warm_worker_activation_barrier` trigger and explicitly for fleets provisioned before that trigger existed, preserving existing holds while keeping added claimants fenced until `register → inspect → activate`. As an upgrade boundary, `seed_warm_worker_activation_barrier` and explicit `--expand-group` seeding apply to barrier-provisioned fresh fleets: pre-trigger rosters or databases missing an activation row are refused rather than silently repaired, and operators must provision or re-seed activation rows explicitly before admission. Pre-expansion realizations remain observable, settleable, publishable, and cold-recoverable under the expanded fleet roster. Post-expansion `--visit-roster` and `--poll-roster` validate previously delivered pre-expansion selections through `report_policy_history` and `group_migrations` without dropping equality checks or rewriting stored selections.

*Assignment inspection, safe unused retirement, and post-join replanning.* `replan-unused-managed-warm-group` now always preserves a racing `claimed` launch without modifying it (unconditional fencing and the `--if-unclaimed` flag have been removed; `--require-replacement` is retained). Use:

* `inspect-assignment-managed-warm-group CONFIG TRIGGER_ID` — read-only bracketed JSON snapshot of assignments, hold flags, launch state, actor identity, and quiescence evidence (zero database mutations).
* `replan-unused-managed-warm-group CONFIG TRIGGER_ID CLAIMANT [FALLBACK_CLAIMANT] [--require-replacement]` — always returns `claimed` without modifying a launch that won the claim race; `--require-replacement` checks fallback admissibility, current `workerActivationBarrier` activation (when enabled), and capacity atomically inside the writer transaction before releasing the target hold, returning `fallback-occupied` or `fallback-unavailable` with zero writes when no replacement can be granted. Replacement grants `assignment = a + 1` to the enrolled fallback claimant seat (requiring that seat to have a currently activated actor at the moment of the writer transaction when the barrier is enabled); binding to a specific `WorkerInstance` and `ExecutionIdentity` occurs atomically at `Start` (`claimAt`).
* `replan-quiesced-managed-warm-group CONFIG TRIGGER_ID CLAIMANT FALLBACK_CLAIMANT` — replans a pending request whose winning assignment is already released (`held = false`) with authoritative launch closure (`retired-unused` or `retired-claimed` with non-null `quiet_evidence`), never manufacturing quiet evidence.

To detect mixed-version deployments before invoking replanning, inspect `hydra-scheduler-postgres --help`: the current binary omits the removed `--if-unclaimed` flag. Never send an unflagged `replan-unused-managed-warm-group` command to a coordinator of unknown version. When recovering an existing `retired-claimed` entry reported by `inspect-assignment-managed-warm-group`, branch on `held` and `quiet`: if `held` is `true` and `quiet` is `null`, use `replan-lost-managed-warm-group` only after independently verifying external termination of the exact `actor` instance; if `held` is `false` and `quiet` is `"whole-action-joined"`, use `replan-quiesced-managed-warm-group` (a joined action is distinct from a terminated Pod and requires no death claim).

In the [AWS examples repository](https://github.com/ConnorBaker/hydra-examples), `nixos-ha` and `managed-ec2` run replicated PostgreSQL or RDS with fixed evaluator and builder hosts, while `eks-fleet` pairs RDS PostgreSQL, stateless replicated coordinators with HiGHS and mutual in-flight evaluator successors, the elected PostgreSQL scaler, and stock worker Pods. The {bpref "warm-pool-controller"}[standalone PostgreSQL scaler] serves a separate managed pool and {bpref "warm-pool-controller"}[refuses controlled intake]. Its fixture uses PostgreSQL and simulates Kubernetes.

## Which requests can a successor fence?

* *EKS workloads.* Hydra requests worker replicas. [Cluster Autoscaler](https://docs.aws.amazon.com/eks/latest/best-practices/cas.html) can add nodes for unschedulable Pods. The base chart’s hostname pin excludes a replacement with a different name. A pool selector broadens placement but grants no authority.
  * Stop unfenced writers and retries before migration. The opt-in {bpref "warm-pool-turns"}[Deployment fence] requires each writer to read the pinned Deployment before checking its ledger epoch and to patch conditionally on UID and version. The successor changes the version on each target. An old request can still commit on an untouched target. Complete {bpref "warm-pool-controller"}[roster installation] before releasing writers.
* *EC2 host counts.* Outside Kubernetes, [SetDesiredCapacity](https://docs.aws.amazon.com/autoscaling/ec2/APIReference/API_SetDesiredCapacity.html) accepts a count without an expected version and can trigger termination. A delayed call can undo a successor’s change even after the {bpref "warm-pool-turns"}[actuator] refuses new reservations from the old owner. Serialize requests by holder term and exact {bpref "host-capacity-intent"}[pool history, revision and target]. Retain the first receipt and reconcile or fence outstanding calls before takeover.

The fixed host supports readback after a lost {bpref "managed-warm-worker-service"}[term transfer] reply. PostgreSQL host-group and warm-pool scaler election is implemented via `WarmPool.Postgres.Managed.Election` ({ref "postgres-host-group-operator"}[`postgres-host-group-operator`]), while external cloud ASG term-transfer automation remains separate. Require each receiver to confirm the successor before advertising ownership.

## When can a host run work?

Provision trusted Nix hosts and preserve {ref "remote-evaluator-deployment"}[evaluator journals] across replacement. The EC2 adapter remains open. An accepted target can still have no hosts. [Cloud Map’s discovery revision](https://docs.aws.amazon.com/cloud-map/latest/api/API_DiscoverInstancesRevision.html) tracks registration changes and omits health changes. Verify the instance’s group and incarnation, then the executor’s distinct lifetime, trusted endpoint, store and launch scope. Recheck {bpref "host-capacity-intent"}[membership authorization] at {ref "executor-directory-interface"}[registration]. Require a protected grant and {bpref "warm-pool-controller"}[launch permission]. Charge delegated host work even outside Pod limits.

If a host never joins, recover its reservation. Reuse it only for the bound claimant, store and launch scope. Fence and retire unused permission before granting a replacement. A late registration must never revive it. If the {bpref "grpc-placement-session-refinement"}[planner endpoint] changes, recover committed assignments from the ledger and send a fresh snapshot to the replacement for new work.

For planned removal, close admission and fence new starts while preserving settlement. [EKS scale-in](https://docs.aws.amazon.com/eks/latest/userguide/managed-node-groups.html) can terminate nodes despite disruption budgets. [Auto Scaling events](https://docs.aws.amazon.com/eventbridge/latest/ref/events-ref-autoscaling.html) are best effort. Test Spot reclamation without warning. A [termination hook](https://docs.aws.amazon.com/autoscaling/ec2/userguide/gracefully-handle-instance-termination.html) can expire or outlast the instance. {ref "worker-loss-deployment"}[Keep the charge] until verified unused retirement or quiescence of the entire attempt, including delegated processes. Recover the original inputs before replanning and publish only the attributed result.
