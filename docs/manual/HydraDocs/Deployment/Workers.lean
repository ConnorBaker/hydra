import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"
set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Realization workers and outputs" =>
%%%
tag := "realization-worker-deployment"
%%%

The gateway can select a {ref "worker-stores-deployment"}[store endpoint] directly. To assign builds through the {ref "named-queue-deployment"}[named queue], run a worker with access to its ledger or use a {ref "named-authority-deployment"}[direct worker on another host]. To keep an output after a managed build, configure {ref "named-retention-deployment"}[retention] before relying on the result.

# Worker store endpoints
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

## nix-grpc-store
%%%
tag := "nix-grpc-store-deployment"
%%%

For flake builds from CI, keep `FARM` pointed at the farm’s `grpc://` address. With a matching nix-grpc-store plugin, `nix build --store "$FARM" --eval-store auto .#packages.x86_64-linux.default` evaluates locally and sends builds to the farm. Hydra’s Helm chart exposes no compatible Nix store endpoint. Hydra’s {ref "headless-admission-deployment"}[headless queue] consumes registered work. [Farm CI commands](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/docs/kubernetes.md#L413-L453)

The Linux flake packages `nix-with-grpc-store` and `nix-grpc-store-server` for the pinned Nix version. Use `hydra-web-grpc-store` or `hydra-realization-worker-grpc-store` where the gateway or worker itself opens a `grpc://` store. The [farm chart](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/docs/kubernetes.md#L8-L18) requires a separate niks3 release.

For {ref "warm-worker-deployment"}[worker staging], a niks3 binary cache URL can serve as `derivationCache` if it exposes the full derivation closure to stock Nix over HTTP(S) with the required trust settings. Publishing build outputs alone need not supply the derivation or its inputs. The {ref "warm-transfer-checks"}[transfer test] uses a signed HTTP cache. Neither `jobset-distribution` nor the transfer test exercises the farm chart or niks3. [Farm cache and API addresses](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/docs/kubernetes.md#L32-L35)

If you already run niks3, use its HTTP(S) cache read URL for {ref "named-receipt-deployment"}[receiving named outputs] and provision the signing public key separately. Arrange for a trusted publisher to push the selected closures. In the {ref "scheduled-niks3-checks"}[scheduled example], the driver uses the {ref "named-order-deployment"}[local issuer] for the first selected output after worker retention. The controller calls the publisher through `--deliver-named` for that output. The driver pushes the other three directly. In this setup neither the queue nor the web gateway uploads the outputs. The web page reports build results without certifying cache availability.

The `nix-grpc-store` service runs next to the Nix daemon that imports, realizes, and serves the closure. The pinned client validates static input and output requirements before delegating the build. It can report sibling outputs alongside the requested one. Hydra checks the reported paths and projects the selected name in its response. [Pinned farm client](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/src/client/build.cc#L636-L668)

The direct store offers a Nix worker-protocol tunnel and separate RPCs for path queries, bulk imports, and NAR downloads. Several RPCs carry Nix worker-protocol records in protobuf envelopes. The farm places ready derivations on compatible workers through scheduling and build RPCs. The client rejects nested derived paths and requires statically known input and output paths, which excludes floating content-addressed outputs. The server checks for statically known output paths before admitting a build. [Wire records](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/proto/nix_remote.proto#L23-L72) [Store RPCs](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/proto/nix_remote.proto#L122-L146) [Scheduling RPCs](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/proto/nix_remote.proto#L275-L278) [Static farm paths](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/src/client/build.cc#L651-L668) [Nested derived paths](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/src/client/build.cc#L740-L746) [Worker admission](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/src/daemon/main.cc#L594-L606)

The farm rebuilds placements from reconnecting workers after scheduler loss. If the scheduler places the same derivation twice, it can revoke the newer placement when the original worker reconnects. An assignment or a cached verdict needs separate evidence for Hydra's request history and destination. Concurrent realizations of an input-addressed path may produce different bytes, so attribution follows the accepted artifact in the destination observation. [Farm restart](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/docs/farm.md#L29-L63) [Superseded placement](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/src/daemon/dispatcher.cc#L303-L321)

The import registers paths individually before optional cache publication. An interruption after registration begins can leave a valid subset of the closure. The server requires signature checks and disallows repair for imports from the write role. Realization uses temporary roots scoped to a daemon connection for its inputs and outputs through publication. An adapter must establish coherent usability in the named destination after failure and justify any promised lifetime. [Import and publication](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/src/daemon/main.cc#L372-L423) [Optional cache](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/src/daemon/cache.hh#L86-L102) [Scoped connection](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/src/daemon/main.cc#L156-L160) [Temporary roots](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/src/daemon/main.cc#L694-L701)

# Realization worker app

Run `nix run .#hydra-realization-worker -- ./worker.json` to serve the Lean realization control protocol over native gRPC. An optional IPv4 `HOST:PORT` overrides `127.0.0.1:50070`. Choose a SQLite or PostgreSQL slot ledger, a {ref "named-queue-deployment"}[named SQLite ledger] or a {ref "named-authority-deployment"}[remote named authority]. Fixed profiles supply `originStore`, `targetStore`, `derivationPath`, and `outputName`. Requests name a held profile and the grant that authorizes it. The service exposes binding, start, observation, revocation, completion, quiescence, and settlement. It delegates realization and closure inspection to Nix.

Upgrade the controller and worker together. Custom peers must match the generated protobuf encoding exactly for completion requests and replies. Every completion reply now echoes the submitted derivation, output name and path in field 6, including unsuccessful replies. Upgrading only one side can leave the caller without confirmation even when the worker committed the decision. Once both sides agree, retry the exact command with the original dispatch, scope and evidence. A missing confirmation authorizes neither another launch nor a release.

Use the default worker app for a prepared local store, including a store staged from a stock Nix binary cache. Select `nix run .#hydra-realization-worker-grpc-store -- ./worker.json` if the worker itself uses a `grpc://` Nix store. The managed execution boundary uses the worker's local Nix even when the additional store client is installed.

For fresh derivations, configure a `launchScopes` array alongside or in place of `profiles`. Each scope supplies `key`, `originStore`, `targetStore`, `systems`, and optional `storeDir` whose default is `/nix/store`. Give each scope a distinct key in its reservation authority and preserve the physical store bindings across replacement. Enable `ledger.durableLaunches` on the process that opens the ledger. The controller writes an exact version 1 descriptor into the grant with the scope key, origin selector, target selector, store directory, derivation and output name. Supply a specific `outputPath` when discovery established it. An absent path leaves it to the checked realization observation. Changing the derivation therefore requires a new grant and does not change the worker configuration.

The worker checks the selected graph and required system from that origin before consuming a fresh launch permission. An unavailable or ineligible graph leaves the grant unused. The caller can retry the current grant or retire it through worker control. Query the worker for checked build evidence before recording success. The gateway's direct status-only worker route uses fixed profiles. The {bpref "web-dynamic-worker-realization"}[evidenced SQLite route] also recovers an output path that evaluation left unknown. Both launch policies support the managed worker's prepared-local-store restriction. See {bpref "fresh-scoped-worker-start"}[scoped worker admission].

## Protect launch permissions across restarts

Where fixed profiles allow `ledger.durableLaunches` to be off, route every command for an assignment to one worker process through settlement. Two independent caches on the same ledger can both launch that assignment, or one can revoke the assignment and release the hold for the other's active work. After a crash, keep uncertain work charged. A restarted worker has a fresh cache.

Before allowing overlapping workers or recovery across restarts, enable the {bpref "durable-worker-launch-permission"}[durable launch journal]. Set `ledger.durableLaunches = true` on every worker, even for a fixed SQLite gateway route. Do this before the first grant or drain all untracked work and fence the old launchers first. Keep the same journal, reservation history and profile bindings across replicas and restarts. Consumed permits remain charged on replacement. Lost contact supplies no evidence that a Nix daemon or external builder has stopped.

The journal guards launch permission but worker observations can still differ. If worker B binds before worker A starts and A's reply is lost, B can report pending even after A commits success. B cannot use that stale entry to repeat the launch or release A's hold. For live progress, query A. For managed recovery, bind the assignment on a fresh worker with the same execution boundary. See the {bpref "controller-worker-trace-refinement"}[worker history obligation].

Protect the {bpref "worker-ledger-continuity"}[SQLite reservation history] from the first open through replacement. Each reservation namespace acquires its own random identity when the adapter first creates its lineage table. Keep that table and the rest of the database together. An empty lineage table blocks reopening. An independently initialized database with identical grants fails the identity check on an open handle. A copied database carries the same identity, so exclude writable copies and stale writers.

Use the pinned SQLite shell for every participant, including detached executors. Before substituting another build, run `python3 lean-tests/SQLiteTransactions.py /absolute/path/to/sqlite3` in the pinned development environment. Require the shell to roll back earlier writes in a failed batch, both for a command argument and for a single line on standard input. An error exit alone gives insufficient evidence. The runtime does not run this probe.

## Configure managed builds and staging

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

## Connect the worker ledger and recover held work

For a local SQLite ledger, set `ledger.database` to its absolute path. For a {bpref "postgres-managed-worker-launches"}[fixed PostgreSQL writer], set `ledger.backend` to `"postgres"` and configure `ledger.postgres.service` and `ledger.postgres.serviceFile`. The absolute service file identifies a single writer and supplies its host, port, database, role, and transport settings. All workers for the pool use the same database, `ledger.pool`, and `ledger.slots`.

For PostgreSQL, `ledger.json` records the absence of a SQLite identity. It cannot distinguish two PostgreSQL writers. Reserve the directory for one pool and one continuous history across restarts and promotions. Enforce exclusive writer access externally and fence obsolete routes before a replacement can serve.

Keep the service file and any libpq `passfile` at protected paths accessible to the supervisor and detached service after the supervisor stops. Keep passwords out of worker configuration, arguments, and inherited environment variables. The supervisor and detached executor select the service explicitly. Preserve that binding while calls remain outstanding. Moving the writer requires the {bpref "postgres-worker-launch-refinement"}[promotion correspondence].

The worker {bpref "scoped-worker-recovery-sweep"}[revisits the held scope in bounded pages] from startup onward. An active or uncertain occurrence remains charged. The worker can release a retired, superseded, or resolved hold once the authority and exact quiescence observation become available. The managed local executor {bpref "managed-nix-result-recovery"}[retains a checked build transcript] for successful work. A replacement can report that result through worker control. The sweep can also retire {bpref "managed-nix-joined-failure"}[joined Nix command failures] and recover their capacity while the logical generation remains pending. Within an already bound directory, compatible older records may supply only quiescence. Host-loss recovery and current artifact availability have separate guarantees.

The `realization-worker-grpc` VM check drives the standalone worker over native Lean gRPC from a separate guest. The worker fetches signed inputs from a gRPC store, realizes the named output through its local Nix daemon, and replays the same guarded completion. A started attempt remains held without a whole-attempt quiescence observation. A separate loopback test races two starts and checks refusal of changed completion evidence and settlement of a revoked attempt that never started.

## Use a worker from the gateway

For {bpref "web-native-worker-realization"}[native realization from the web gateway], configure an unused registry and `remote.reservations`. Set `remote.realizationWorker` with the worker's `name`, IPv4 `host`, `port`, and `profiles`. Each profile specifies its worker `key`, `derivationPath`, `outputName`, and expected `outputPath`. Its `originStore` defaults to `tools.store`. Specify `targetStore` to bind the expected build store as well. The worker profile must match these fields and the store directory. Provision the inputs at the store named by the worker profile. The fixed route serves single-evaluator jobsets with status-only completion.

With SQLite, the gateway and worker share the protected database, pool, and slot limit. With a fixed PostgreSQL writer, set `remote.registry.backend` to `"postgres"` and set `remote.registry.postgres.service` and `remote.registry.postgres.serviceFile`. Every gateway connects to one common registration database and agrees on the worker route, pool, and quota. The worker and its detached executor use their corresponding libpq target for the same database and pool. Start the worker with `ledger.durableLaunches = true` and the managed execution scope for PostgreSQL.

For {bpref "web-dynamic-worker-realization"}[fresh derivations with recoverable observed paths], start with an unused SQLite registry. Replace the gateway's `remote.realizationWorker.profiles` with `dynamicScope` containing `key`, `originStore`, `targetStore`, and `systems`. The origin must match `tools.store`. On the worker, supply a matching `launchScopes` entry with `storeDir` matching `tools.storeDir`, omit `profiles`, and set both `ledger.durableLaunches` and `ledger.evidencedResults` to `true`. Use the same database, pool, and slot limit on both sides. Preserve the fixed endpoint and exact scope on restart. The gateway activates a separate evidenced authority before the worker accepts calls. This deployment serves a single evaluator and uses the worker's checked historical receipt for successful outputs.

For {bpref "native-retained-publication"}[automatic publication] on this dynamic SQLite route, set `remote.realizationWorker.publication` before accepting work. Keep `remote.reservations` and omit `remote.publication`. Give the gateway access to the worker’s target store as `sourceStore` and preserve the output closure there until delivery. Set a `destination` label, a local receiving `store`, an absolute protected `rootDirectory` for GC roots and a distinct unsigned 64-bit `authority` for each publication registry sharing the directory. The {ref "managed-publication-checks"}[recovery test] uses two stores on one host.

The registry binds the completion policy and exact native worker configuration before accepting work. The service file paths and roles can differ across hosts. Their configuration must keep all participants on the same protected writer. A stale or redirected service file pointing at a different writer can break that assumption. The fixed-writer gateway has no route fence for promotion. Artifact retention and cross-host execution-boundary recovery have their own requirements.

For a SQLite gateway, set `remote.realizationWorker.movableEndpoint` to `true` to allow its IPv4 address and port to change. Keep the same worker ledger, profile configuration, and execution boundary, and enable `ledger.durableLaunches` on the worker. To upgrade a previously address-bound registry, deploy the updated worker and restart the gateway with this option and `previousEndpoint` containing that registry's former `host` and `port`. The transaction compares the full previous policy before writing the scope. An exact retry preserves the original scope and grant records. Once the upgrade succeeds, remove `previousEndpoint` and point later gateways at the current address.

This {bpref "movable-native-worker-endpoint"}[scoped worker route] keeps the same logical worker and protected reservation history. A different ledger or claimant is refused before launch. Moving a physical execution to another host requires recovery or transfer of the execution boundary. PostgreSQL and native worker fleets continue to use their currently supported route policies.

## Routed PostgreSQL gateway and worker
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

# Running a direct worker on another host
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

## Fetch inputs before claiming a launch

To use the {ref "producer-cache-deployment"}[evaluator’s published cache], add `"derivationCache":"https://cache.example.org/ci/"` to the worker’s launch scope. Direct `namedAuthority` workers accept an HTTP, HTTPS or file cache URL without query or fragment. Keep the cache URL out of the dispatch. Match the selection and placement with identical `originStore` and `targetStore` selectors. Use `local`, `local?root=/absolute/path`, `daemon` or `daemon?real=/absolute/path`. Match the logical store directory throughout. Configure trust for both the client and the receiving store. Omit the cache field for prepositioned inputs.

With a current assignment the worker can import missing paths before claiming the launch. It {bpref "nix-advertised-staging-trace"}[checks the advertised metadata] and verifies the entire receiving closure, including reused paths. It also checks the selected output and system. Protect the cache and establish that it advertises the evaluator’s intended closure. Keep the verified inputs available through the build.

A readable derivation can still have a missing input archive. After a failed staging attempt, repair the cache, allow for negative caching and retry `execute-realizations` for the same held grant. Partial imports can remain. Staging may repeat or race a gate change. Even a worker that eventually fails the {bpref "named-instance-claim"}[instance check] can fetch inputs. A successful transfer alone authorizes no build.

# Getting the output of a named build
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

# Retaining a named result locally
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

# Receiving a named result at another destination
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

# Delivering one retained output with niks3
%%%
tag := "named-delivery-deployment"
%%%

Use this route when the worker should push a retained closure on request and a separate host should verify and root it. The operator starts one listener for one order and runs the {bpref "named-delivery-command"}[delivery command] on the worker. Choose this route or {ref "named-receipt-deployment"}[manual import] before the first delivery. The listener refuses an existing binding for this key without its own delivery record.

## Provision one order

* Start with {ref "named-retention-deployment"}[worker retention]. Keep the worker registry, root and bytes protected through confirmation. Both hosts use their own local `/nix/store`. Give the publisher read access to the worker’s local store and the receiver permission to import and register indirect roots. Use persistent filesystems with locking and atomic rename for both registries.
* Configure a signed niks3 cache. Trust its public key on the receiver. Install the publisher separately on the worker by absolute path. Give only the publisher upload access. The packaged worker supplies Nix. A publisher wrapper must provide paths for any other helpers.
* Protect the cleartext gRPC connection against eavesdropping and impersonation. Authenticate both peers externally. The {bpref "named-delivery-echo"}[reply check] correlates messages. The receiver name and directory alone cannot authenticate a host.

## Issuing an order for a scheduled job
%%%
tag := "named-order-deployment"
%%%

Use `--issue-named` on the original managed `named-sqlite` worker. It needs local access to both SQLite files of the {ref "named-queue-deployment"}[scheduled queue]. Set `selection.registrations` to the absolute database path in `remote.registry`. The worker configuration names the ledger. The issuer reads these histories separately. Protect them together with the execution boundary and retention registry. A forked restore can reuse the same identifiers.

The producer must use the registered attempt (number zero), with one evaluation grant and ordinary reports. The adapter requires a generation-zero build and excludes inventory reports and replacement grants with a predecessor.

Keep the queue’s original limits and selection policy. The {bpref "named-delivery-registration"}[registration check] requires the first answer for this job to be positive and list the selected output exactly once. If registration precedes the report checkpoint, retry after the checkpoint. The evaluation can still be open.

On each host prepare a private persistent directory such as `/var/lib/hydra/send-1`. On the worker put the original `grant.json` and complete `retained.json` there. Supply `worker.reference` separately from the trusted job record. Keep its exact contents on one line. Use the same worker account, configuration and Nix settings as for retention.

Use the submitted `triggerId` and the corresponding `invocation` in `hydra_jobset_runs` under the project and jobset scope. Write the invocation as a decimal string without leading zeros. A later run may already appear on the jobset page. Keep the job segments exact. `["early.job"]` and `["early","job"]` are different selections even if their output bytes agree.

From the checkout root, use jq to prepare `issue.json` once. Supply the actual paths, receiver and selection.

```
set -euC
umask 077
d=/var/lib/hydra/send-1
jq -e --rawfile source "$d/worker.reference" '{
  history, scope, source: ($source | rtrimstr("\n")),
  receiver: "release", directory: "/var/lib/hydra/received",
  selection: {
    registrations: "/var/lib/hydra/registry.sqlite",
    project: "demo", jobset: "main",
    trigger: "8c217a15-3584-47cf-a482-fc50528dacc0", invocation: "1",
    job: ["early.job"], output: "dev"
  }
}' "$d/grant.json" > "$d/issue.json"
```

Only `history` and `scope` come from `grant.json` here. Reserve an unused absolute order path and its `.issuance`, `.issuance.new`, `.lock` and `.new` companions. Run the following command before starting the receiver.

```
d=/var/lib/hydra/send-1
nix run .#hydra-realization-worker -- --issue-named ./worker.json /var/lib/hydra/retention \
  "$d/issue.json" "$d/retained.json" "$d/order.json"
```

The {bpref "named-delivery-worker-read"}[worker check] recovers the winning dispatch even after capacity release, checks the result of the retired launch and verifies current retention. The {bpref "named-delivery-attribution"}[order] uses the winning operation and assignment from the ledger. A floating output gets its path from the worker result.

Keep the {bpref "named-delivery-issuance"}[issuance record] `order.json.issuance` with the original inputs. If interrupted, repeat the same command. It rechecks the evidence and can recover a missing `order.json` from that record. It refuses an existing order without its record. The fresh observation can have a new tag, but keep the original receipt and tag on every retry. Issuance cannot repair missing retention. The order alone omits the jobset and trigger. Authenticate the selection and authorize the receiver independently.

## Using another issuer

Other trusted issuers can supply the same order directly. They must tie the receipt to the intended job, revision and selected output. Include the six string fields of `grant.json`, the winning `claimant` and the full original named capacity string as `descriptor`. Write grant numbers and claimant as decimal strings without leading zeros. Add the receiver name `receiver`, its absolute registry path `directory`, the pinned worker reference `source` and the entire original worker receipt `receipt`, including its tag. The descriptor must specify both stores, target `local` and store directory `/nix/store`. Preserve its exact bytes even if it omitted the output path.

## Start the receiver and deliver

Provision the same authenticated `order.json` independently on both hosts. Keep it unchanged across retries. Replace the example addresses and paths. Run from matching checkouts. On the receiver save `listener.json` beside the order. Use the cache’s read URL.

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

## Recover and recheck

After an uncertain reply, repeat the same `--deliver-named` command. A push can repeat and an interrupted import can leave unrooted paths. Preserve both histories, including the receiver’s per-key `.delivery.json` record. Never roll either side back. A confirmed reference on either side restricts retries to observation. A released binding or a missing root after confirmation cannot be repaired by retrying.

Once `ack.json` holds a confirmed report, check current retention without uploading. Keep the receiver running.

```
d=/var/lib/hydra/send-1
nix run .#hydra-realization-worker -- --check-named-delivery "$d/sender.json" "$d/order.json" "$d/ack.json"
```

After outstanding calls finish, stop the foreground receiver with Ctrl+C. Restart it with the same order, registry and store before retrying.

Size `maxBytes` on both peers for each complete protobuf message, including the echoed request and receiving report. A timeout or oversized reply can follow a successful install. The deadline applies to each client call. Bound the publisher and receiver operations separately.

The {ref "scheduled-niks3-checks"}[test driver] invokes the issuer and schedules retries. The queue and web gateway do neither. Delivery does not change completion, release a root or prove future availability.

# Pausing a competing local build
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
