import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"
set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Remote evaluators" =>
%%%
tag := "remote-evaluator-deployment"
%%%

Choose an evaluator and decide where its source and journal will live. For {ref "queue-recovery-deployment"}[guarded recovery], start with {ref "journal-provisioning"}[journal provisioning]. For separate build stores follow {ref "producer-cache-deployment"}[derivation publication] and the {ref "named-authority-deployment"}[worker setup].

# Evaluation worker app

Run `nix run .#hydra-evaluator-worker -- ./evaluator.json` on the evaluation host. The worker listens on `127.0.0.1:50060` by default. An optional IPv4 `HOST:PORT` selects its bind address. The configuration supplies a SQLite `journal` path and `profiles` with `key`, `source`, and `evaluationArgs`. The launcher supplies pinned Iets and SQLite executables. The worker reads the configured source and options for the requested profile. A controller supplies the profile key and attempt identity through the native gRPC start operation and reads committed pages by attempt and ordinal. The current app uses h2c with a trusted controller.

Iets is the default. For direct `nix-eval-jobs`, provision the pinned executable on the evaluator host with `nix build .#nix-eval-jobs --out-link ./pinned-evaluator`. Keep that GC root and obtain the absolute path with `realpath ./pinned-evaluator/bin/nix-eval-jobs`. Set the worker profile's `bindingDescriptor` to `{"nixEvalJobs":"/absolute/path/to/nix-eval-jobs"}`. Set `nixEvalJobs` on the corresponding gateway `remote.profiles` entry to the same path. The launcher still provides Iets. Each direct producer receives `evaluationArgs` followed by `source`. Use arguments supported by that producer and allow instantiation when workers need the resulting derivations. Controlled Iets contexts and branch inventories remain specific to Iets.

The worker records the profile, source, arguments, and evaluator executable with each attempt. The controller checks that binding against its expected profile before accepting the journal view. The operator supplies the stable input and evaluator environment for the judgment being made. An exact replay observes the existing binding without launching another producer. A restarted evaluator can serve its retained pages when it reopens the journal. Replacement of an abandoned producer needs a new authorized attempt.

The `evaluator-start` two-guest VM passed with an independent protobuf client. It exercised fresh and repeated starts, refused changed or unknown profiles, read a genuine Iets report while evaluation was open, and recovered the exact committed page after restarting the evaluator. The evaluator used its configured daemon store. The report service carries discovery observations. Workers obtain the derivations and input closure through their configured store endpoints.

## Supervise a managed evaluation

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

## Staging an evaluator source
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

## Provisioning a protected evaluator journal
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

## Recording managed evaluation phases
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

## Publishing derivations from a managed evaluator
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

## Repairing a missed export

Run the {bpref "producer-publication-repair"}[repair command] on the evaluator host with the original {ref "journal-provisioning"}[protected journal], managed profile, executable and input bindings. Keep `managedIets` and `derivationPublication` configured. If `intent.json` contains the retained realization intent's evidence, extract the producer citation with `jq`.

```
jq '.headlessReport | {authority, invocation, attempt, ordinal, binding, name, output, derivation, outputs}' intent.json > citation.json
nix run .#hydra-evaluator-worker -- --repair-publication ./evaluator.json ./citation.json
```

Supply exactly these fields. Preserve the canonical decimal strings for `invocation`, `attempt` and the zero-based `ordinal`. Keep `binding` as lowercase hexadecimal including the 32-byte operation token, `name` as literal components and `outputs` as the complete ordered list of name and path pairs, including any `null` paths. The scheduler's operation, assignment and store selector stay outside the citation.

The command reads the cited positive report from an open or sealed journal and checks the configured selection against the unique matching managed profile. It attempts one export under the current cache policy and verifies the closure even on a warm cache. Retry the same citation after an error or lost reply. A lost origin or damaged cache can require separate restoration. A successful check describes that transfer only. It creates no grant, launches no producer and provides no guarantee of later availability.

To retry on every evaluator startup, add `"repairPublicationOnStartup": true` at the top level of `evaluator.json`. This requires a provisioned `prelaunchAuthority` and the managed publication configuration above. The {bpref "producer-publication-sweep"}[background pass] applies the current export policy to matching committed reports, including previously published ones. It can publish even if the listener fails to bind. Keep the original profile, executable and store mapping stable and permit only appends to the report history. Do not run `VACUUM` during the scan.

Each startup scans through the initial maximum report row identifier. A failed export leaves later reports eligible. An inventory error stops the pass. Interrupted scans, failed exports and later appends can require an explicit repair or another startup. Repeating Start alone does not launch a scan.

# Trigger registry listener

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

## Assigning invocation ranges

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

# Connecting the web gateway

For a single evaluator or a fixed web shard, a retained authority beginning with `hydra-journal-v1:` selects the {ref "journal-provisioning"}[protected route]. A malformed identity with this prefix prevents attachment. The direct and pooled gateways use the identity for Start and reads. In scheduled mode the gateway observes the original attempt and the scheduler issues Start. The gateway never invokes Prelaunch.

The optional `remote` web configuration chooses an evaluator `authority`, IPv4 `host`, and `port`, with a profile mapping for each configured jobset. The evaluator profile's source, arguments, and executable agree with the expected binding. The authority names the durable attempt and journal namespace. Preserve that identity and the journal when moving the endpoint. A SQLite or PostgreSQL `registry` supplies the gateway's trigger, registration, and completion records. The configured evaluator endpoint and the `tools.store` origin for derivation transfers serve separate roles.

Use one shared trigger registry for gateways that reach the same evaluator journal. Separate registries need disjoint invocation ranges, as in the Kubernetes fixture, or separate journal histories. A collision with a different binding leaves the affected evaluation pending. An identical binding looks like an exact replay. See {bpref "durable-journal-invocation-allocation"}[invocation allocation].

An exact trigger retry keeps the original profile, executable and operation. A single placement also fixes the journal at registration. With {ref "evaluation-alternatives"}[scheduled alternatives] the trigger preserves a roster and the grant fixes the journal. To change providers on one journal, add a new worker profile key and update the gateway mapping for fresh triggers. Keep the old profile available until every accepted start has completed. To change journals, move the old endpoint into `remote.retainedEvaluators`, for example `[{"authority":"old","host":"127.0.0.1","port":50060}]`, and set `remote.evaluator` to the new authority and endpoint. Configure each authority once. With `remote.evaluationAdmission`, include both authorities before opening the pool and exchange their active and retained roles on restart. Preserve the original journal and input bindings for all outstanding runs.

In {ref "named-queue-deployment"}[scheduled mode] the scheduler checks the remote journal binding, registers selected outputs and recovers grants. On the direct store route, the gateway registers selections and dispatches only on a fresh guarded assignment. A recovered direct call without a terminal decision stays pending. A persisted terminal verdict can outlive the gateway's in-memory output details. Recovering the path and publication evidence requires a retained observation.

## Share evaluator slots and worker reservations

To share a limit on evaluator producers, set `remote.evaluationAdmission` to `{"pool":"evaluation","slots":2}` when first opening a jobset registry. All gateways for this pool use the same protected database, roster of journal authority names, pool name, and quota. With SQLite the quota can cover the active and retained evaluator authorities and fixed shard workers in the same registry. With PostgreSQL use an explicit registry service or the routed native worker configuration. The PostgreSQL gateway binds the evaluation policy and completion policy together before it serves requests. Its evaluation pool has a separate quota from native realizations.

The gateway retries registered evaluations waiting for capacity. It releases a slot on a verified journal terminal showing the producer never launched, the successful exit of a directly configured producer, or the exact managed cgroup receipt on an opted-in route. A refused Start call alone cannot release a slot. An observation without the required execution evidence leaves the hold charged. See {bpref "shared-gateway-evaluation"}[shared gateway evaluation].

For multiple gateway processes on one host, set `remote.reservations` to an object such as `{"pool":"realization","slots":2}` on an unused SQLite registry. Configure every gateway to open the same protected local database with the same pool name and quota. The quota must fit every configured worker's call limit because the shared pool applies to all workers together. The pool releases a slot after a checked synchronous realization response or a pre-dispatch rejection. An unavailable worker response leaves the issued call pending and its slot charged. See {bpref "shared-gateway-realization"}[shared gateway realization].

The direct shared mode persists the {bpref "shared-gateway-historical-realizations"}[winning worker and selected path] with the success decision. A replacement can display that path from the original receipt. Current availability requires a store observation or the retained publication mode below.

## Publish results and protect the registry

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

# Splitting one evaluation across hosts

The {bpref "remote-evaluation-chunks"}[Lean shard driver] accepts a fixed set of Iets chunk assignments. Use the same immutable logical Nix store path and compatible pinned tooling at every evaluator. A worker needs the input closure available at that path. Each assignment names the evaluator authority, origin store, profile, and child attempt. Construct the profile using `ParallelEvaluation.profileFor` so worker configuration and the controller's expected binding agree on the parent, snapshot, context, and geometry. The controller uses the existing native Start and page calls at each endpoint.

The driver forces pure evaluation and disables IFD for this path. It restricts invocation options, including aggregate rewriting. A profile binding records the declared context. The deployment establishes that the staged source, evaluation environment, and origin store have that meaning. Callback work can proceed on an attributed report while other shard readers run. Callback replay preserves the report's citation. The recipient must make its effects replay-safe. A completed read accounts for journal positions within that attempt. It supplies no additional name coverage.

For a fixed sharded web jobset, set `remote.shards` to an array of policies with `project`, `jobset`, and `plan`. The plan supplies `snapshot`, `context`, an absolute `iets` executable path, numeric `depth` and `parallelism`, and a `workers` array in chunk order. Each worker supplies `authority`, `host`, `port`, `originStore`, and `profile`. Use one SQLite trigger registry for the cooperating gateways. An all-sharded configuration can omit `remote.evaluator` and `remote.profiles`. Ordinary jobsets can still use that separate evaluator. To quota the actual producer processes across gateways, enable `remote.evaluationAdmission`. The `parallelism` setting bounds reader tasks per traversal. Each shard slot is released independently of other children and parent closure. See {bpref "shared-shard-evaluator-admission"}[shard admission].

Set `remote.shardReplayReports` to configure the number of rows the gateway can replay per settled child during closure. For ordinary capture a positive budget applies to each verification pass, with a default of 100,000 rows. Progress resumes from the retained ordinal on the next reconciliation or after a restart. A zero budget leaves any nonempty ordinary journal pending. Mixed capture keeps a whole-journal budget bounded by its retained inventory limit. Pending details show checked progress or the row count that exceeded the bound. This gateway setting can change across restarts while the retained run and producer journals preserve their identities. See {bpref "iets-shard-replay-budget"}[replay bounds].

Provision each worker's profile for the same source and user options as the jobset. Append `--pure-eval`, `--option allow-import-from-derivation false`, and `--max-jobs 0`, followed by `--chunks COUNT`, `--chunk INDEX`, and `--chunk-depth DEPTH`. For this static form, its `bindingDescriptor` uses `version` 2, the UTF-8 byte arrays of `snapshot` and `context`, and `authority`, `originStore`, `chunk`, `count`, and `depth`. The configured profile stays fixed across trigger IDs. The gateway binds each fresh trigger's operation to each child's journal in the Start exchange. Keep the original journal namespaces, source, effective context, and artifact origins available to recover previously accepted runs.

To move a listener serving an existing run, reopen its original durable journal at the new address, update its `host` and `port` under the active `remote.shards` plan, and restart the gateway. Keep `authority`, `originStore`, and `profile` unchanged. The gateway requires the new listener to show the original attempt and binding before resuming that journal. A new address serving an empty journal leaves this run pending. The `parallelism` setting comes from the active configuration and can change across gateway restarts. Keep the original admission route attached to its original journal while it can still receive Start. See {bpref "web-shard-listener-reattachment"}[listener reattachment].

## Mixed report and inventory rows

For {bpref "web-mixed-shard-orchestration"}[mixed capture], run `nix build --no-link --print-out-paths .#iets-with-branch-inventory` on Linux. Set the evaluator's top-level `iets` and the gateway shard plan's `iets` to the same absolute `bin/iets` path from that package. The evaluator app uses this configured executable when supplied.

Set the plan's `inventoryRowLimit` to a positive count per producer. Keep the worker's version 2 `bindingDescriptor` and add `"branchInventory": {"version": 1, "rowLimit": N}` with that same count. Use the same snapshot, context, authority, origin, and chunk fields. In this mode, stop the profile arguments after `--max-jobs 0`. The direct launcher supplies `--emit-branch-inventory` and the chunk options from the binding. The row limit counts inventories, reports, and diagnostics in one sequence. Mixed capture requires a direct evaluator profile.

The gateway checks the retained inventories for contradictions when sealing the finite request. The configured job names still require positive evidence. An unreported name remains unknown. A row cap breach can leave a readable prefix without a terminal marker.

The site can display a selected realization while any shard remains open. Its successful parent seal concerns the finite configured job names, and each accepted build stages from the cited producer store. The controller retains a partial failure or certified unsatisfied request when supported by checked evidence. An unavailable journal remains pending. The fixed plan supplies the producer placements. Capacity for delegated evaluation and changing those placements safely are separate deployment concerns. See {bpref "web-shard-orchestration"}[static sharded jobsets] and {ref "distribution-study"}[alternative discovery backends].

# Remote discovery correspondence

An agent can run the existing `iets` CLI beside its Nix daemon using a fixed effective input observation and evaluator context. Each accepted report must remain attributable to its invocation. If a replacement starts evaluation anew, give its result a distinct identity or establish that its reports extend the accepted prefix as one admissible discovery. Equal input keys can admit several incompatible discoveries. An eligible accepted report can support dispatch during evaluation. The worker may stage the derivation closure after assignment and establish its usability when consuming it.

The {bpref "single-job-controller"}[one-shot Lean controller] coordinates one evaluator and a local work task. A deployment that resumes discovery across process replacement needs durable invocation and report observations under the delivery contract.

The receiver can close a discovery once it has accounted for the occurrences promised by the delivery interface. An adapter for reordered delivery can identify occurrences by invocation and ordinal and close after accounting for the declared final range. If the adapter acknowledges a resumable cursor, its committed prefix must survive the covered failures at that cursor. A terminal message can arrive while the only valid report for job `b` is still in transit. The receiver must keep `b` unknown at that point and accept the report when it arrives under the same authority. A coverage certificate then specifies the scope in which a missing report establishes absence. Process exit and delivery accounting establish separate facts.

:::theorem "remote-discovery-refinement" (parent := "deployment-refinement") (uses := "accepted-report-prefix, job-membership, reference-closure, report-delivery-refinement") (tags := "open-obligation")
*Open obligation.* Relate an execution with reordered, replayed, or interrupted report delivery to the accepted prefix for the assigned observation. Repeated delivery of one occurrence leaves its accepted answer unchanged. Reports that have lost authority for that invocation leave the accepted view unchanged. Show that the delivery evidence suffices to apply the abstract close with any independently justified coverage, and that dispatch of a known job can use the prefix while it remains open. Establish derivation closure usability at the store where the worker consumes it.
:::

:::proof "remote-discovery-refinement" (uses := "accepted-report-preservation")
Use the checked receiver projection after relating runtime deliveries and retained cursors to its steps. The deployment must justify source attribution, stable report identities, and any coverage certificate. For the `iets` adapter the proof also requires {bpref "iets-derivation-correspondence"}[derivation correspondence].
:::
