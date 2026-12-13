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

Each {bpref "warm-pool-controller"}[warm pool] claimant has one Deployment and stable Service. A committed grant can wake a cold worker. A pending request without a grant cannot. An optional {ref "warm-pressure-deployment"}[pressure rule] can prepare a standby before its first grant. Readiness and available capacity are separate observations.

For a new pool, prepare the image and queue before installing the {ref "kubernetes-helm-deployment"}[worker chart]. For an existing pool, use {ref "warm-worker-inspection"}[inspection] to check the current bindings. See {ref "worker-loss-deployment"}[worker loss] or {ref "replace-scaler-deployment"}[scaler replacement] before changing a live deployment.

The scaler requests zero or one replica per configured claimant. The optional {ref "highs-placement-deployment"}[HiGHS planner] proposes placements. The queue checks and charges its own resource limits. Neither step sets Pod resource limits or changes the host Nix daemon’s settings.

On each host, configure `max-jobs` for concurrent local builds and `cores` for the parallelism hint passed to each builder as `NIX_BUILD_CORES`. Pod limits do not constrain work delegated to the host daemon. The separate {ref "cpu-arbitration-deployment"}[freeze and thaw controls] require isolated managed builds and exclude these daemon builds.

Reserve distinct claimant numbers on the ledger for each worker and for unrelated evaluators. Check retained grants before reusing a number. The scaler sees every held assignment for that claimant. An evaluator grant can wake a builder with the same number even when it uses none of the builder’s slots. Different resource names do not isolate those charges.

# Prepare the worker image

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

# Prepare the queue and listeners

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

# Install and bind the release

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

## Optional cache and inventory settings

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

## Install and record the Deployment identities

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

## Check eligibility and configure input probes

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

# Start the scaler and admit work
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

## Check readiness and admission

After a failed request for zero replicas, check the Deployment and gate again. A lost reply can leave zero desired replicas without a `scaledDown` report. A `cold` report alone does not establish drain. Before requesting a transition from zero to one, the scaler requires current zero counts and an empty Pod list. An initially warm worker may lack the activation label but still needs a verified Ready Pod. Each ready Deployment observation, including during steady service, adds a client command to list Pods and ReplicaSets. The API reads each resource type separately.

A different ready Pod under demand requires a conditional write and a fresh observation. The scaler binds the UID from that fresh read. A previously admitted UID remains eligible until the gate closes or the new binding commits. A container restart within one Pod preserves the UID.

A footprint reply uses the configured store identifier. It does not check Pod admission. Protect both the probe and dispatch routes so that they reach the same store.

Run the {ref "queue-loops-deployment"}[three scheduler loops] from the named queue example with `routed.json` under separate supervision. Provision the gateway and evaluation route separately. Only under the whole-attempt assumption, set `trustDirectSuccess` on each direct evaluator route and `namedAuthority.trustDirectSuccess` on both workers to allow release on success. Otherwise even successful direct executions can leave the pool full.

A grant for `"20"` can wake the second Pod. Keep `execute-realizations` running while its Service has no endpoint. It can retry the held assignment as the Pod becomes available. After settlement and the idle grace it can return to zero.

The {bpref "warm-pool-commit-safety"}[version check] protects the replica update. The {bpref "kubernetes-warm-worker-scaling"}[adapter] relies on ordered reads and conditional writes. Protect templates, configuration and authority routes. Before a change, pause admission, drain all attempts, stop the scaler and fence old workers. Preserve outstanding bindings, including older `daemon` descriptors. A replacement Pod cannot establish that an earlier daemon build stopped. The {ref "warm-worker-checks"}[worker loss scenario] requires the charge to survive.

# Inspecting the warm pool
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

# Recover after worker loss
%%%
tag := "worker-loss-deployment"
%%%

Keep delayed deletions confined to the old rollout. A [Pod deletion by name](https://github.com/kubernetes/kubernetes/blob/v1.36.6/pkg/controller/controller_utils.go#L566-L573) can affect a replacement if that name is reused. Prevent name reuse while deletion remains possible. Protect the Service route and fence partitioned listeners. A delayed claim presenting the old UID fails after a different UID is admitted. An earlier dispatch reaching the replacement can still result in a valid claim. Rebinding cannot cancel permission already issued.

After losing a direct worker, keep the same protected ledger and authority route. A request awaiting its first grant has no dispatch to recover. Keep `execute-realizations` scanning held grants with `routed.json`. If you use `--once`, repeat the sweep after a failure. The consumer recovers the original request, generation, operation, claimant, assignment and reservation descriptor including demand. Let the scaler admit the replacement Pod. Keep its launch profile, store and any cache consistent with that assignment.

An empty worker cache can {bpref "named-replacement-bind"}[bind the current dispatch] while the permission is still unused. The permission and dispatch checks are separate reads. Another worker can claim between them. Preparation may repeat and only a fresh successful claim permits submission. If the authority reports a consumed permission, a new direct worker cannot recover the action. Keep unresolved work charged. Neither a failed RPC nor a missing input proves that the permission remains unused or that the daemon has stopped.

The {ref "warm-jobset-checks"}[browser test] supplies the same derivation independently on each worker host. The test fixes its placement lists and orders submissions so that each eligible host already has the derivation when needed. The scheduler does not discover the hosts’ store contents in this setup. A worker starting from zero replicas can use its host’s populated store. Route `resultWorkers` to the corresponding Services if the gateway should request {bpref "scheduled-worker-result"}[worker observations]. After contraction the evaluator’s report can remain visible without a live worker reply.

# Replacing a scaler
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

# Warming a standby under load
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

## Supplying a Linux allocation reading

On the source host choose a unit containing the intended allocation. For a dedicated Nix daemon this can be `nix-daemon.service` only if the builds remain in that cgroup or its descendants and unrelated clients are excluded. The worker Pod’s counters miss CPU consumed by the host daemon’s builders. Use a protected configuration such as `/etc/hydra/primary.json`.

```
{"worker":"hydra-worker-a","unit":"nix-daemon.service","intervalMs":1000}
```

Run `nix run .#hydra-phase-collect -- --baseline /etc/hydra/primary.json` on Linux for one observation. The packaged binary also accepts an absolute `systemctl` field or `HYDRA_TELEMETRY_SYSTEMCTL`. The interval is a positive 32-bit wait in milliseconds. Use the actual elapsed timestamps for rates.

Provision the consumer's expected meter independently. Match the configured source worker name and set `clockId` from `/proc/sys/kernel/random/boot_id` on that host. For a socket-activated daemon, start the service first. Require a nonzero invocation ID. Obtain `incarnation` and the cgroup using `systemctl show -p InvocationID -p ControlGroup -- nix-daemon.service`. For `scope`, use `provider` equal to `linux-cgroup-v2`, `identity` equal to the cgroup without the leading slash, `domain` equal to `resourceGroup` and `memoryBasis` equal to `charged`. Recheck these bindings after restart or reboot before changing the trusted configuration.

## Delivering readings automatically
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

## Publishing from a one-shot collector instead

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
