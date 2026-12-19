import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Realization workers and outputs" =>
%%%
tag := "realization-worker-deployment"
%%%

:::table +header
* * Deployment
  * Worker access
* * Direct gateway
  * Configured {ref "worker-stores-deployment"}[Nix store]
* * {ref "named-queue-deployment"}[Named queue]
  * Shared ledger or {ref "named-authority-deployment"}[remote authority]
* * Protected output
  * Managed worker with {ref "named-retention-deployment"}[retention] configured before launch
:::

# Worker store endpoints
%%%
tag := "worker-stores-deployment"
%%%

`hydra`, `hydra-web` and `hydra-realization-worker` use stock Nix. Evaluator and worker control uses native Lean gRPC independently of store transport. Stage inputs before dispatch or let a managed worker or {ref "named-authority-deployment"}[direct named worker] fetch a published derivation closure.

Direct placement uses the web `workers` array. Each entry supplies a name, store, `systems` and `slots`. The controller stages the derivation closure from the source store, realizes the selected output through Nix and checks it at the assigned worker. Slots limit one gateway process. For status-only routes, arrange destination copies separately with Nix.

For {bpref "direct-gateway-placement"}[process-local placement] with a separate planner, use `hydra-web-gateway`. Run `nix run .#hydra-scheduler -- 127.0.0.1:50061` and set `realizationPlanner` alongside `workers`.

```
"realizationPlanner": { "host": "127.0.0.1", "port": 50061, "timeoutMs": 5000 }
```

* Without a planner endpoint, the gateway uses the built-in finite planner. This is the only option for `hydra-local-direct`.
* Configured planner — numeric IPv4 or `localhost`, native gRPC over h2c, default timeout 10 s. Deferral or failure returns a placement diagnostic without a worker call.
* The durable `remote` listener rejects this option. For `remote.plannedRealization`, configure the endpoint only on the {ref "headless-reconciliation"}[separate controller] running `--reconcile`.

For `grpc://` stores run `nix run .#hydra-web-grpc-store -- ./gateway.json`. The VM check `nix build -L .#checks.x86_64-linux.jobset-distribution` stages two derivations with `AddMultipleToStore` and calls `BuildDerivation` on separate `nix-grpc-store-server` guests during evaluation. It checks UI attribution and each output closure on its worker. The controller and sibling lack that output.

## nix-grpc-store
%%%
tag := "nix-grpc-store-deployment"
%%%

Set `FARM` to the farm’s `grpc://` address. With a matching plugin, `nix build --store "$FARM" --eval-store auto .#packages.x86_64-linux.default` evaluates locally and builds there. Hydra’s Helm chart exposes no such endpoint. Its {ref "headless-admission-deployment"}[headless queue] consumes registered work. [Farm CI commands](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/docs/kubernetes.md#L413-L453)

The Linux flake pins `nix-with-grpc-store` and `nix-grpc-store-server` together. Clients opening `grpc://` stores use `hydra-web-grpc-store` or `hydra-realization-worker-grpc-store`. The [farm chart](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/docs/kubernetes.md#L8-L18) requires a separate niks3 release.

{ref "warm-worker-deployment"}[Worker staging] accepts a trusted niks3 HTTP(S) read URL as `derivationCache`. Serve the complete derivation closure, including inputs. The {ref "warm-transfer-checks"}[transfer test] uses a signed HTTP cache. Neither it nor `jobset-distribution` tests niks3 or the farm chart. [Farm cache and API addresses](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/docs/kubernetes.md#L32-L35)

For {ref "named-receipt-deployment"}[receiving outputs], configure the cache read URL, signing public key and a trusted publisher. The {ref "scheduled-niks3-checks"}[scheduled test] uses the {ref "named-order-deployment"}[local issuer] and `--deliver-named` for one retained output. The driver pushes three others directly. The queue and gateway perform no upload. Build status gives no cache guarantee.

*Store and farm contracts*

The `nix-grpc-store` service runs beside the daemon that imports, builds and serves artifacts. [Pinned farm client](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/src/client/build.cc#L636-L668) can report sibling outputs. Hydra checks paths and returns the selected name.

* The direct store tunnels the Nix worker protocol and supplies query, bulk import and NAR download RPCs. Some protobuf envelopes contain Nix records. The farm places ready derivations on compatible workers. [Wire records](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/proto/nix_remote.proto#L23-L72) [Store RPCs](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/proto/nix_remote.proto#L122-L146) [Scheduling RPCs](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/proto/nix_remote.proto#L275-L278)
* The client requires static input and output paths and rejects nested derived paths. The server requires static output paths. Floating content-addressed outputs are excluded. [Static farm paths](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/src/client/build.cc#L651-L668) [Nested derived paths](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/src/client/build.cc#L740-L746) [Worker admission](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/src/daemon/main.cc#L594-L606)

* After scheduler loss the farm reconstructs placements on reconnect and can revoke a newer duplicate. Verify request history and destination separately from assignments or cached verdicts. Input-addressed builds can differ in bytes. Attribute the accepted destination artifact. [Farm restart](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/docs/farm.md#L29-L63) [Superseded placement](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/src/daemon/dispatcher.cc#L303-L321)

* Imports register individual paths before optional publication. Interruption can leave a valid subset. The write role requires signatures and forbids repair. Daemon connection roots protect realization inputs and outputs through publication. Justify coherent destination usability and any longer lifetime separately. [Import and publication](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/src/daemon/main.cc#L372-L423) [Optional cache](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/src/daemon/cache.hh#L86-L102) [Scoped connection](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/src/daemon/main.cc#L156-L160) [Temporary roots](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/src/daemon/main.cc#L694-L701)

# Realization worker app

`nix run .#hydra-realization-worker -- ./worker.json` serves native Lean gRPC. Optional IPv4 `HOST:PORT` overrides `127.0.0.1:50070`. Use SQLite or PostgreSQL slots, a {ref "named-queue-deployment"}[named SQLite ledger] or a {ref "named-authority-deployment"}[remote authority]. Requests identify a grant and its work. The worker handles binding, start, observation, revocation, completion, quiescence and settlement. Nix realizes and inspects closures.

Upgrade controller and worker together. Match the generated protobuf encoding exactly. Completion reply field 6 echoes derivation, output name and path even on failure. A mixed deployment can commit without confirmation. After upgrading, retry with the original dispatch, scope and evidence. Missing confirmation authorizes neither relaunch nor release.

Use the default app for a prepared local store or stock binary cache. For `grpc://` run `nix run .#hydra-realization-worker-grpc-store -- ./worker.json`. Managed execution always uses local Nix.

:::table +header
* * Launch policy
  * Required configuration
* * Fixed `profiles`
  * Profile key, `originStore`, `targetStore`, `derivationPath` and `outputName`. Direct status-only gateway routes use these profiles.
* * Dynamic `launchScopes`
  * Unique authority-local `key`, `originStore`, `targetStore`, `systems` and optional `storeDir` (default `/nix/store`). Enable `ledger.durableLaunches` at the ledger owner.
:::

On the worker control wire, `HeldDispatch.profile` carries the complete launch descriptor. Preserve the exact value from the grant, including any named capacity binding.

Scopes can coexist with profiles. Preserve physical store bindings across replacement. A version 1 grant descriptor fixes scope, both selectors, store directory, derivation, output name and any known `outputPath`. A new derivation needs a new grant.

{bpref "fresh-scoped-worker-start"}[Scoped admission] checks the origin graph, selected output and required system before consuming permission. On missing or ineligible inputs retry or retire the grant. Require checked worker evidence for success. The {bpref "web-dynamic-worker-realization"}[evidenced SQLite route] can recover a previously unknown path. Managed builds require prepared local stores under either policy.

## Protect launch permissions across restarts

*Process-local permissions.* With durable launches off, keep each fixed assignment on one process through settlement. Two caches can launch twice or revoke and release another process’s active hold. A restart loses the cache. Keep uncertain work charged.

*Replicas or restarts.* Enable `ledger.durableLaunches = true` on every worker before the first grant, including fixed SQLite routes. For upgrades, drain untracked work and fence old launchers. Preserve the {bpref "durable-worker-launch-permission"}[journal], reservation history and profiles. Consumed permits remain charged across replacement. Lost contact cannot establish quiescence of daemons or external builders.

*Stale observations.* B can bind before A starts and still report pending after A commits success and loses its reply. B cannot repeat the launch or release A’s hold from that entry. Query A or bind a fresh managed worker to the same boundary. See {bpref "controller-worker-trace-refinement"}[worker histories].

*SQLite continuity.* Each reservation namespace gets a random identity on lineage table creation. An empty table blocks reopening. An independently initialized database fails the {bpref "worker-ledger-continuity"}[open handle’s identity check] even with identical grants. Copies retain identity. Preserve the whole database and exclude writable copies and stale writers.

Use pinned SQLite wherever a process opens the database, including detached executors with local SQLite access. Before substitution run `python3 lean-tests/substrates/SQLiteTransactions.py /absolute/path/to/sqlite3` in the pinned development environment. Require rollback of prior writes in a failing batch passed by argument and on one stdin line. An error exit alone is insufficient. The runtime omits this probe.

## Configure managed builds and staging

{bpref "managed-local-nix-execution"}[Managed execution] requires Linux systemd service privileges, `nixbld` and local builds without delegation.

* Initialize once under a private persistent parent with `nix run .#hydra-realization-worker -- --init-managed-nix /var/lib/hydra/executions`.
* Set `managedNix.directory` to that path and `ledger.durableLaunches` to true. The app pins local Nix and `systemd-run`. Override `managedNix.systemdRun` only by absolute path.
* Set both selectors to `local`. Prepare derivations and inputs in `/nix/store` before admission unless using staging.

Preserve profiles, journal and host-local boundary together. Every worker and delayed executor needs one {bpref "managed-nix-retirement"}[decision history]. Path aliases can share it. Copied identities can allow prevention in one directory and execution in another. Fence old routes before moving.

For floating content-addressed outputs enable `"ca-derivations"` for evaluation, transfer and inspection on both hosts (NixOS `nix.settings.experimental-features`). The {bpref "managed-nix-floating-selection"}[helper] enables `nix-command ca-derivations` only for an inspected floating declaration, otherwise `nix-command`. An unknown path alone cannot identify a floating declaration. Keep the evaluator report intact. The joined build result supplies the path.

For GC protection through {ref "named-retention-deployment"}[handover], drain old workers and upgrade detached helpers with them. Only managed `named-sqlite` supports this option. Set a private persistent absolute registry before launch.

```
"managedNix": {
  "directory": "/var/lib/hydra/executions",
  "retentionDirectory": "/var/lib/hydra/retention"
}
```

Omitting `retentionDirectory` leaves the build unprotected. `managedNix` rejects null registry paths and unknown fields. Preserve protection mode, both directories and Nix tools for recovery.

The worker hard-links `ledger.json` on first binding. For SQLite it records namespace and history. Detached executors can only verify it. Keep it with `boundary.json`, decisions and quiescence records. Existing `.decision` or `.quiescence` files without a binding prevent adoption. Drain and reconcile under the original deployment, fence old executors, retain old records and initialize a fresh boundary.

For on-demand staging add `"derivationCache":"https://cache.example.org"` to the launch scope. Use an HTTP(S) URL with a host or an absolute file URL such as `file:///srv/cache`. Keep both selectors `local` and `storeDir` at `/nix/store`. Trust the signer in worker Nix. Use the {ref "producer-cache-deployment"}[evaluator publisher] or a signed `nix copy --derivation` of the complete closure.

Worker staging, footprint reads and named receipt cache settings share the same URL check. Use lowercase schemes and a port from 1 to 65535 if specified. Omit queries and fragments. Percent-encode spaces and non-ASCII text. Paths and HTTP user information must decode to UTF-8 without ASCII control characters. Protect credentials separately because Nix diagnostics can include the URL.

For managed HTTP and HTTPS transfers, give the worker a private writable temporary directory with room for the uncompressed derivation closure per concurrent check. Nix copies the whole closure into a fresh file cache there, including paths the worker already has. Hydra verifies that copy, checks the source advertisement again and stages locally from the temporary cache. Missing remote archives still block preparation on a warm worker. Ordinary exits remove the temporary cache. A killed process can leave files behind.

Use an absolute temporary path containing letters, digits or `/._-`. Other path spellings use the same full source verification as a `file://` cache and can fetch remote archives again during copy.

Before claiming, the worker observes the cached derivation, copies its closure, compares both stores’ metadata to that observation and checks local graph, output and system. Establish the cache’s correspondence to the evaluator independently and preserve inputs through execution.

## Run a managed PostgreSQL worker in a Pod
%%%
tag := "postgres-managed-pod-deployment"
%%%

Run `hydra-managed-warm-worker-postgres-pod CONFIG` in an image with its own writable, initialized Nix store, stock Linux Nix, and a configured `nixbld` group. Keep its companion executables and Nix settings in the image. Prepare the exact derivation and closure in that store. The {bpref "managed-warm-local-build"}[local process manager] joins the build and all descendants. Keep all execution in the Pod’s private process namespace and exclude daemon sockets, external builders, and mounts that delegate process custody.

Set `HYDRA_WORKER_INSTANCE` from Downward API `metadata.uid`. Give `CONFIG.directory` a private, precreated parent on `emptyDir`. The launcher creates the execution directory for that UID exactly once. A failed supervisor requires Pod replacement. The volume survives a container restart and is removed when the Pod is deleted. Preserve original boundary records before deletion when possible. Missing local evidence leaves an unsettled charge in place.

Use the {bpref "postgres-warm-scaler-command"}[PostgreSQL scaler] with the same retained fleet and claimant. For an independently supervised plain fleet, use {bpref "managed-warm-automatic-advertisement"}[automatic advertisement] to check the admitted UID at the fixed Service address. For {bpref "managed-warm-directory-refresh"}[operator refresh], first confirm that the exact Pod is the sole ready endpoint and supply its UID and the observed directory revision. A ready socket supplies no launch authority. Preserve the {bpref "managed-warm-pod-worker"}[original occurrence and charge] until the protected worker confirms settlement or unused retirement.

Build the stock Linux OCI archive with `nix build .#hydra-managed-warm-worker-postgres-pod-image`. That image registers its preloaded runtime closure (such as `bash` and `glibc`) in `/nix/var/nix/db/db.sqlite` without binary-cache signatures. When enabling `advertisedDerivationCaches` with `require-sigs = true`, either set `"importAdvertisedSignatures": true` in the worker configuration (which imports signatures from the profile's advertised cache only for preloaded closure members whose local metadata matches the signed advertisement before staging) or import preloaded tool signatures with `nix --store local store copy-sigs`. To bootstrap with Helm, render `managedWarmWorkers`, extract `workers.yaml` from each bootstrap ConfigMap and create its worker objects once. Record the created Deployment UIDs for the scaler, which owns replica changes after bootstrap. See the [chart instructions](https://github.com/ConnorBaker/hydra/blob/c589757d3/deploy/helm/hydra/README.md#bootstrap-managed-postgresql-worker-pods) and [example values](https://github.com/ConnorBaker/hydra/blob/c589757d3/deploy/helm/hydra/examples/managed-warm-workers.yaml).

The Helm render and Lean decoder checks cover the generated manifests and worker settings. The {bpref "managed-warm-pod-worker"}[stock Pod check] exercises UID-bound launch and settlement with the installed worker.

## Serve one static named selection per grant

Start a dedicated Linux worker with `nix run .#hydra-realization-worker -- --serve-joint CONFIG 127.0.0.1:50080`. Only the {bpref "joint-worker-command"}[joint worker protocol] and health service run on this listener. Keep it on an authenticated, trusted route. The packaged worker supplies SQLite, local Nix, systemd and its build helper.

Provision a dedicated evidenced SQLite pool through the owning controller, including its active reservation scope. Use `--init-managed-nix` for a fresh execution directory. Supply a JSON object with exactly these fields.

* `database`, `directory` and `retentionDirectory` give separate absolute paths to that ledger, the execution directory and a private retention directory. Use canonical paths and a single cooperating writer for each authority. Exclude other supervisors and inventory sweeps.
* `pool` names the pool. `slots` and `claimant` are decimal strings for the installed capacity and permitted claimant. Pin `history` and `scope` independently to the activated ledger’s two hexadecimal identities. Copy the text of `boundary.json` into the string `boundary`. Set `destination` to the local retention authority’s logical name.
* `allowed` is a nonempty array of exact work objects. Each has a `derivation` store path and sorted `outputs` such as `[["dev",null],["out",null]]`. Replace a null with a known path to constrain that name. The descriptor fixes the local store and standard namespace. It takes no generated steps or wildcard selectors.

The controller grants the canonical descriptor from `NamedDemand.encode` using its existing reservation authority. Recover that exact call with `WorkerDispatch.recover`. Use `Grpc.Joint.client` and `Port.call` with the pinned route and destination policy. Poll `advance` until ready. Preserve the returned selection for `commit`, `retain` and `settle`. After a lost completion response use `read` for historical evidence. Keep the successor binding protected through settlement and for the full promised lifetime. Release belongs to a separately authorized owner. Missing replies, refused actions or missing protection can require operator recovery. Never recreate the ledger or reuse an occurrence to resolve uncertainty.

The {bpref "joint-scheduler-visit"}[opt-in scheduler visit] drives these commands for one protected enrollment. The gateway and ordinary scalar scheduler retain their existing behavior. The installed exercise in `ManagedNixEvidence.lean` covers both direct grants and a staged evaluator report followed by scheduler admission.

## Connect the worker ledger and recover held work

Omitting `ledger.backend` selects SQLite. Use `ledger.database` only for SQLite. Fixed and routed PostgreSQL targets require `ledger.backend = "postgres"`.

:::table +header
* * Ledger
  * Connection
* * SQLite
  * Absolute `ledger.database`.
* * {bpref "postgres-managed-worker-launches"}[Fixed PostgreSQL]
  * `ledger.backend = "postgres"`, `ledger.postgres.service` and absolute `ledger.postgres.serviceFile`. Specify writer host, port, database, role and transport.
:::

Share database, `ledger.pool` and `ledger.slots` across the pool.

The status-only PostgreSQL worker leaves the lineage pin empty. The evidenced worker records the PostgreSQL domain and identity in `ledger.json`. Dedicate the directory to one pool history. Enforce writer exclusivity and fence obsolete routes externally.

Both processes select the service explicitly. Preserve the binding during outstanding calls and protect the service file and libpq `passfile`. Detached services need access after supervisor exit. Exclude passwords from worker settings, arguments and environment. Writer moves require {bpref "postgres-worker-launch-refinement"}[promotion correspondence].

The worker control protocol calls the settled phase `RETIRED`. At that point the reservation has been released. An attempt in `STOPPING` or `QUIESCENT` also blocks new starts. Neither phase confirms release. A lost release reply can leave the local phase at `QUIESCENT`.

From startup the worker {bpref "scoped-worker-recovery-sweep"}[scans held work in bounded pages].

* Active or uncertain attempts stay charged. Retired, superseded or resolved holds require authority and exact quiescence evidence for release.
* A replacement can report a {bpref "managed-nix-result-recovery"}[checked successful transcript]. Older records in a bound directory may supply only quiescence.
* {bpref "managed-nix-joined-failure"}[Joined Nix failures] can retire and release capacity with the generation still pending. Host loss and current artifact availability require separate checks.

`realization-worker-grpc` exercises cross-guest control, signed gRPC store inputs, local daemon realization and completion replay. Started work stays held without whole-attempt quiescence. Loopback tests race starts, reject altered completion evidence and settle an unstarted revocation.

## Use a worker from the gateway

Single-evaluator routes require a fresh registry, `remote.reservations` and `remote.realizationWorker` with `name`, IPv4 `host` and `port`.

* {bpref "web-native-worker-realization"}[Fixed profiles, status only]. Set `profiles` to matching worker `key`, `derivationPath`, `outputName` and expected `outputPath`. `originStore` defaults to `tools.store`. Specify `targetStore` to pin the build store. Match store directories and provision inputs there.

* SQLite participants share a protected database, pool and slot limit. For fixed PostgreSQL configure `remote.registry.backend = "postgres"`, `remote.registry.postgres.service` and `remote.registry.postgres.serviceFile`. Gateways agree on registration database, worker route, pool and quota. Worker and detached executor target that database and pool through libpq. Require durable launches and managed execution for PostgreSQL.

* {bpref "web-dynamic-worker-realization"}[Dynamic SQLite, checked historical receipt]. Replace `remote.realizationWorker.profiles` with `dynamicScope` containing `key`, `originStore` matching `tools.store`, `targetStore` and `systems`. Match `launchScopes` on the worker and `storeDir` to `tools.storeDir`. Omit worker profiles. Enable `ledger.durableLaunches` and `ledger.evidencedResults`. Preserve endpoint and scope on restart. The gateway activates the evidenced authority before worker calls.

* {bpref "web-fixed-postgres-evidence"}[Dynamic fixed PostgreSQL, checked historical receipt]. Use the same dynamic scope on the gateway and worker with both execution stores set to `local` under `/nix/store`. Select the same named libpq writer, pool and quota. Enable `ledger.durableLaunches` and `ledger.evidencedResults` with `managedNix`. Start from a fresh managed history and preserve the worker's execution directory across replacement. The gateway activates the route before dispatch.

For {bpref "native-retained-publication"}[automatic publication] on either dynamic backend, set `remote.realizationWorker.publication` before admission. Keep `remote.reservations` and omit `remote.publication`. Give the gateway access to `sourceStore` (worker target) and preserve the closure until delivery. Include `destination` label, local receiving `store`, absolute protected GC `rootDirectory` and distinct unsigned 64-bit `authority` per registry sharing that directory. The {ref "managed-publication-checks"}[test] uses two stores on one host.

For gateway replacement in either dynamic configuration, preserve the registry, reservation history, evaluator journal and destination roots. The gateway may still need to publish a committed worker result. It checks retention before displaying the path.

Registration pins completion policy and worker configuration. Service paths and roles can differ while targeting the same protected writer. A redirected file can violate this condition. Fixed gateways lack promotion fencing. Provide retention and cross-host execution recovery separately.

For SQLite endpoint changes set `remote.realizationWorker.movableEndpoint` and `ledger.durableLaunches` to `true`. Preserve ledger, profiles and execution boundary. To migrate an address-bound registry, upgrade the worker, then restart the gateway with `previousEndpoint` holding the former `host` and `port`. Migration compares the full prior policy. Exact retries preserve scope and grants. After success remove `previousEndpoint` and use the current IPv4 address and port.

The {bpref "movable-native-worker-endpoint"}[scoped route] rejects changed ledgers or claimants before launch. Moving execution requires boundary recovery or transfer. PostgreSQL and fleets retain their own routing policies.

## Routed PostgreSQL gateway and worker
%%%
tag := "routed-realization-deployment"
%%%

Provision the PostgreSQL pair and initial route before startup. Set `remote.registry.backend` and `ledger.backend` to `"postgres"`. Match `remote.registry.postgresRoute` to `ledger.postgresRoute`. Detached executors need the supervisor’s provider and writer services.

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

For SQLite routes share one independently durable `database` across processes. Override bundled `sqlite` by absolute path.

For an independent PostgreSQL authority replace outer `database` with `postgres`. Substitute actual cluster identifiers from `SELECT system_identifier FROM pg_control_system()`.

```
"postgres": {
  "service": "ci-routes",
  "serviceFile": "/etc/hydra/pg_service.conf",
  "database": "hydra_routes",
  "systemId": 1,
  "dataSystemId": 2
}
```

Set the same `routeAuthority` in the plan. Run `nix run .#hydra-postgres-promote -- provision PLAN_JSON` then `nix run .#hydra-postgres-promote -- promote PLAN_JSON`. Use a separate route cluster for availability during data outages. Grant route readers and data applications access to cluster identifiers. Physical replication preserves them. Ensure durable route acknowledgements and fence old writers independently.

To let clients select the current route primary without changing their service file, configure both route endpoints in the `ci-routes` libpq service.

```
[ci-routes]
host=routes-primary.internal,routes-standby.internal
dbname=hydra_routes
target_session_attrs=read-write
```

Keep the former route primary excluded and establish replay through the protected cutoff before promotion. The service selects a writable connection. It relies on the deployment to designate that endpoint and preserve its history.

Match plan scope and writer names. Services select named instances with application credentials. Grant data roles table access, `hydra_authority_gate` schema access and `admit` execution. The promoter needs route migration and writes plus data administration.

* Require a fresh routed registry and pool, managed durable launches and shared reservations. Pool bindings reject fixed connections and changed scopes or external authorities. Migrate local pools explicitly.
* Registration and worker state wait for the new gate. A detached executor retries pending routes for up to 60 s after claim consumption. Failure to recover the exact claim keeps the hold charged.
* Preserve the evaluator journal and worker-local execution boundary. See {bpref "postgres-worker-launch-refinement"}[open correspondence obligations].

Choose the {bpref "web-routed-worker-realization"}[status-only route] with fixed profiles, or the {bpref "web-routed-postgres-evidence"}[evidenced route] with `dynamicScope`, `ledger.evidencedResults`, and local managed Nix. Both use one evaluator per run. Use a separate fresh evidenced pool and preserve the activation, destination policy and execution directory through promotion. The routed evidence fixture promotes the active PostgreSQL writer during a charged build and checks the same result and receiving-store retention afterwards.

# Running a named worker on another host
%%%
tag := "named-authority-deployment"
%%%

Place one listener per claimant beside the initialized {ref "named-queue-deployment"}[scheduled queue]. Scheduler and gateway retain local file access. The direct worker uses protobuf/gRPC for {bpref "named-direct-authority"}[launch] and {bpref "named-direct-completion"}[completion]. Externally authenticate both ends of cleartext HTTP/2. Allow only the claimant’s trusted worker. Disable replay and response caching.

After `reconcile --once`, read history and scope on the ledger host using the queue configuration. This checks pool, limits, registration binding and any retained source pin without initialization or enrollment. Protect both file paths throughout. SQLite can create WAL sidecars.

```
nix run .#hydra-scheduler -- named-pins ./queue.json
```

Replace `HISTORY` and `SCOPE` with the returned lowercase hex strings. Preserve the pins across restart. Copies share pins, so maintain one writable history.

Ledger host `authority.json` requires the queue’s pool and limits. Replace example addresses with protected interfaces.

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

Run `nix run .#hydra-realization-worker -- --serve-named-authority ./authority.json 192.0.2.1:50075`. Worker `worker.json` must match pins, claimant, placement systems and stores. Provision derivation closure access.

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

Run `nix run .#hydra-realization-worker -- ./worker.json 192.0.2.2:50070`. Route claimant `"19"` here in `realizationWorkers` and any `resultWorkers`.

The worker’s `namedAuthority.timeoutMs` defaults to 10000 ms per call. The scheduler’s `realizationWorkers[].timeoutMs` and the gateway’s `resultWorkers[].timeoutMs` each default to 5000 ms. All {bpref "scheduled-worker-result"}[worker result lookups] for one detail request share a one-second budget. A lost claim reply can leave an unstarted build charged. Timeout gives no permission to relaunch.

* `namedAuthority.trustDirectSuccess` defaults to false. Success can leave capacity charged indefinitely. Enable only if success covers the {ref "queue-settlement-deployment"}[whole attempt], including descendants and delegated builds.
* For direct execution omit `ledger` and `managedNix`. Drain and fence before changing modes. Direct authority cannot adopt active managed work.

## Publish a headless build from a managed remote worker
%%%
tag := "remote-managed-headless"
%%%

Use a trusted CI client with `services/build-ingress/build_ingress.proto` on the controller’s loopback listener. Run `nix run .#hydra-build-ingress -- /var/lib/hydra/ingress.json 127.0.0.1:50115`. Approve a fixed derivation, input manifest digest, store directory, single output, known expected path, source, policy and exact placements. The client omits `destination`. It needs no Nix plugin. See `examples/headless/README.md` for the registration and issuance files.

1. *Controller.* Add these top-level fields to the authority configuration above and start the same authority command. Keep registration and ledger files here. This listener serves both common checks and {bpref "managed-authority-receipt"}[`ManagedAuthority.Invoke`]. Restrict it to the trusted executor and detached helper.

```
"managedIngress": "/var/lib/hydra/ingress.json",
"destination": {"receiver":"release","directory":"/var/lib/hydra/received"}
```

2. *Executor.* Keep `namedAuthority`, omit `ledger`, `trustDirectSuccess` and `warmPool`. Configure both stores as `local`, use `/nix/store` and point `derivationCache` at a signed input cache. Initialize the managed boundary as above and include `managedNix.directory` and `managedNix.retentionDirectory`. Start the same worker command. Preserve all execution and retention files across replacement.
3. *Client and scheduler.* Save the scoped token and build before `Submit`. Retry the exact submission after reply loss or recover the key through `Observe`. Run `reconcile` and `execute-realizations`. Check the echoed build, key and successful grant separately from slot release. A lost launch claim may still hold capacity.
4. *Executor operator.* After success and quiescence, use {ref "named-retention-deployment"}[retention] with the remote worker configuration. Put the controller’s exact destination object alone in `destination.json`. Save the original grant, token, approved build, authority, receiving fields and source reference in `issue.json`. Use a fresh absolute order path. Retry the same files after interruption.

```
d=/var/lib/hydra/send-1
nix run .#hydra-realization-worker -- --issue-direct ./worker.json /var/lib/hydra/retention \
  ./destination.json "$d/issue.json" "$d/retained.json" "$d/order.json"
```

5. *Receiver and sender.* Provision the exported order on both hosts. Start the {ref "named-receipt-deployment"}[receiver], then run `--deliver-named` on the executor with the same order and acknowledgement path on retry. Allow the publisher to reach the cache and any signed upload URLs. Check the full receiving closure with `--check-named-delivery`. These are operator actions. Ingress reports the queue decision only.

## Fetch inputs before claiming a launch

Add `"derivationCache":"https://cache.example.org/ci/"` for the {ref "producer-cache-deployment"}[evaluator cache] to the launch scope only. Direct `namedAuthority` accepts the same cache URLs as managed staging. Omit for prepositioned inputs. Match both selectors across selection and placement using `local`, `local?root=/absolute/path`, `daemon` or `daemon?real=/absolute/path`. Match logical store directories. Configure client and receiving store trust.

While assigned, the worker can fetch inputs before claiming. It {bpref "nix-advertised-staging-trace"}[checks advertised metadata], verifies the entire receiving closure including reused paths, and checks output and system. Ensure the cache serves the intended closure and preserve inputs through execution.

Missing input archives can block staging despite a readable derivation. Repair the cache, allow for negative caching and retry `execute-realizations` on the same held grant. Partial imports can remain. Fetches can repeat or precede a failed {bpref "named-instance-claim"}[instance check]. Transfer grants no build permission.

# Getting the output of a named build
%%%
tag := "named-build-output"
%%%

Lean jobset pages report outputs without legacy product downloads, channels or log viewer. Include tarballs or reports inside outputs.

:::table +header
* * Observation or action
  * Scope
* * {bpref "headless-named-realization-consumer"}[Named queue]
  * Checked result in worker store. Upload and retention require separate actions.
* * Scheduled page
  * Evaluator `reportedPath` and optional {bpref "scheduled-worker-result"}[worker `outputPath`] via `resultWorkers`. Neither proves availability.
* * {ref "named-retention-deployment"}[`--retain-named`]
  * Worker root and receipt after managed `named-sqlite` success, retirement and quiescence. Unavailable in the direct greeting.
* * Remote copy
  * {ref "named-receipt-deployment"}[`--receive-named`] after upload or {ref "named-delivery-deployment"}[`--deliver-named`] for coordinated push and verification.
:::

The {bpref "native-retained-publication"}[dynamic SQLite gateway] separately supports automatic publication.

Page rows can reflect different reads. For a multi-output release require a {bpref "named-output-set-transfer"}[joint destination observation] of the selection.

# Retaining a named result locally
%%%
tag := "named-retention-deployment"
%%%

Require managed `named-sqlite` success, retirement and quiescence. For {ref "remote-managed-headless"}[remote execution] use the configured authority in place of local database access. For a colocated worker run {bpref "named-worker-retention"}[local retention] under the worker account with its original `managedNix`, durable launches, absolute `ledger.database`, boundary, store and trust settings. All callers and retries share one absolute registry per boundary. Match `managedNix.retentionDirectory` when protected.

`grant.json` requires exactly six strings. Supply winning `request`, `generation`, `operation` and `assignment` in decimal. For `history` and `scope` read `lower(hex(identity))` at `singleton = 1` in the trusted ledger’s `hydra_resource_reserved_lineage` and `hydra_resource_worker_scope` respectively.

```
nix run .#hydra-realization-worker -- --retain-named ./worker.json /var/lib/hydra/retention ./grant.json > retained.tmp &&
  mv retained.tmp retained.json
```

Retry unchanged after reply loss. Once known, require the reference.

```
nix run .#hydra-realization-worker -- --retain-named ./worker.json /var/lib/hydra/retention ./grant.json "$(jq -r .reference retained.json)"
```

:::table +header
* * Protection
  * Collection and recovery
* * Configured
  * Protection starts when Nix registers a provisional GC root during the build. Preserve execution directory and links even on uncertainty. {bpref "named-output-handover"}[Handover] verifies the replacement registry root before removing the link.
* * Interrupted
  * Both roots may remain. Once the provisional link is gone, retry requires the exact active retention.
* * Omitted
  * Collection can remove the result before first retention.
:::

Save the JSON of selected roots and verified closure. Protect registry, indirect root, ledger and boundary together. Historical success alone cannot show availability. Grant and page remain unchanged. Destination copies require separate checks.

# Receiving a named result at another destination
%%%
tag := "named-receipt-deployment"
%%%

Record the managed worker’s reference alongside history, request, generation and selected output.

```
jq -er '.reference' retained.json > worker.reference
```

Authenticate `retained.json` including tag, single root and complete closure. Supply `worker.reference` independently from the trusted job record. Publish the closure to a binary cache. Trust its signer for input-addressed paths. Neither the binding reference nor cache trust authenticates the job’s receipt.

The one-shot {bpref "named-receipt-recovery"}[receiver] needs no worker service or ledger. Permit local imports and indirect roots. Use an absolute private persistent registry outside recursively scanned root directories. Supply an HTTP, HTTPS or file URL without query or fragment.

```
registry=/var/lib/hydra/received
cache=https://cache.example.org/hydra
workerRef=$(cat worker.reference)
nix run .#hydra-realization-worker -- --receive-named \
  "$registry" "$cache" retained.json "$workerRef" > received.tmp &&
  mv received.tmp received.json
```

Retry uncertain replies with identical inputs and intact registry history. Lost bindings can appear new.

:::table +header
* * Binding
  * `--receive-named`
* * New or pending
  * Compare advertised closure with worker evidence, check Nix trust and fetch missing paths. Verify {bpref "named-receipt-transfer"}[hash, size and direct references] locally for every path, including reused ones, before retention.
* * Active
  * Recover without cache access.
* * Missing root
  * Pending binding permits repair through the cache.
* * Released
  * Refuse.
:::

Failure can leave unrooted paths. Success may reuse paths without testing their remote archives.

For offline checks supply both references and the original worker receipt. Keep the receiving reference from `received.json`.

```
destinationRef=$(jq -er '.reference' received.json)
nix run .#hydra-realization-worker -- --observe-received \
  "$registry" retained.json "$workerRef" "$destinationRef"
```

This verifies current registration and closure without restoring roots. For the {bpref "saved-receipt-recheck"}[saved report check], replace the receiving reference with the complete report.

```
nix run .#hydra-realization-worker -- --recheck-received \
  "$registry" retained.json "$workerRef" received.json
```

Recheck validates the report against worker evidence and registry directory, then observes that reference locally. A changed nonempty tag can pass. Authenticate original replies separately. Protect registry, root and store together. These checks leave completion and worker roots unchanged. They establish neither continuous retention nor independence from worker failure.

# Delivering one retained output
%%%
tag := "named-delivery-deployment"
%%%

Choose {ref "named-receipt-deployment"}[manual import] or one {bpref "named-delivery-command"}[worker delivery] order per key before import. The listener rejects an existing binding without its own delivery record.

## Provision one order

* Protect {ref "named-retention-deployment"}[worker registry], root and bytes through confirmation. Both hosts need local `/nix/store` and persistent registries with locking and atomic rename. Permit receiving imports and indirect roots.
* For cache delivery, trust the signed niks3 cache’s public key at the receiver. Install the publisher by absolute path on the worker with store read access and exclusive upload credentials. The package supplies Nix. Wrappers must locate other helpers.
* Protect cleartext gRPC against interception and authenticate both peers externally. The {bpref "named-delivery-echo"}[echo] correlates replies. Receiver name and directory cannot authenticate hosts.

## Issuing an order for a scheduled job
%%%
tag := "named-order-deployment"
%%%

Run `--issue-named` on the original managed `named-sqlite` worker with local access to both {ref "named-queue-deployment"}[queue databases]. The reads are separate. Protect both histories, execution boundary and retention registry together. Forked restores can reuse identifiers.

:::table +header
* * Source
  * Issuance requirement
* * Gateway
  * Copy absolute `remote.registry.database` to `selection.registrations`. Preserve limits and selection policy.
* * Worker
  * Use the original configuration including `ledger.database`, worker account and Nix settings.
* * Producer
  * Registered attempt zero, one evaluation grant, ordinary reports only.
* * Build
  * Generation zero. Exclude replacement grants with predecessors.
* * {bpref "named-delivery-registration"}[Job citation]
  * Positive first answer listing the output once. If registered before checkpoint, retry after checkpoint. Evaluation can remain open.
:::

Create a private persistent directory such as `/var/lib/hydra/send-1` on each host. On the worker save original `grant.json` and complete `retained.json`. Supply `worker.reference` independently on one line from the trusted job record.

Match submitted `triggerId` to `hydra_jobset_runs` under the same project and jobset. Use that `invocation` in decimal without leading zeros even if the latest run changed. Preserve segments. `["early.job"]` differs from `["early","job"]`.

Prepare `issue.json` once with jq from the checkout root. Substitute actual paths, receiver and selection.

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

Only `history` and `scope` come from `grant.json`. Reserve an unused absolute order path and companions `.issuance`, `.issuance.new`, `.lock` and `.new`. Issue before receiver startup.

```
d=/var/lib/hydra/send-1
nix run .#hydra-realization-worker -- --issue-named ./worker.json /var/lib/hydra/retention \
  "$d/issue.json" "$d/retained.json" "$d/order.json"
```

The {bpref "named-delivery-worker-read"}[worker] recovers the winner even after capacity release and checks retired launch evidence and current retention. The {bpref "named-delivery-attribution"}[order] takes operation and assignment from the ledger. Worker results supply floating paths.

The issuer saves the {bpref "named-delivery-issuance"}[record] `order.json.issuance` before export. Protect it against loss and rollback. After an interrupted export or lost reply, resume without `issue.json` or `retained.json`.

```
d=/var/lib/hydra/send-1
nix run .#hydra-realization-worker -- --resume-named ./worker.json /var/lib/hydra/retention "$d/order.json"
```

* Both commands recheck registration, the winner and live retention before restoring a missing export. `--issue-named` rejects any change to the selection or receipt, including its tag. A fresh observation may have a new tag.
* If the record is missing, resume fails. The exported order omits jobset and trigger. Authenticate the selection and authorize the receiver independently.
* Delivery requires a separate command.

## Using another issuer

A trusted issuer must bind the receipt to job, revision and output. Supply the same order fields.

* Six `grant.json` strings and winning `claimant`. Encode numbers as decimal strings without leading zeros.
* Original named capacity `descriptor` bytes, including any output path omission. Require both stores, target `local` and `/nix/store` directory.
* Receiver name `receiver`, absolute registry `directory`, pinned worker reference `source` and complete original `receipt` with tag.

## Start the receiver and deliver

Provision identical authenticated `order.json` independently on both hosts. Preserve it through retries. Use matching checkouts and substitute addresses and paths. The examples below use a cache. For direct delivery, change both configurations as described below before starting the listener. Save `listener.json` beside the receiver order.

```
{"host":"192.0.2.30","port":50076,"maxBytes":4194304,
 "receiver":"release","directory":"/var/lib/hydra/received",
 "cache":"https://cache.example.org"}
```

```
d=/var/lib/hydra/send-1
nix run .#hydra-realization-worker -- --serve-named-receiver "$d/listener.json" "$d/order.json"
```

Wait for listener bind. No health probe is available. Save `sender.json` beside the worker order. Use the original worker registry for `directory`.

```
{"host":"192.0.2.30","port":50076,"maxBytes":4194304,"deadlineMs":60000,
 "receiver":"release","directory":"/var/lib/hydra/retention",
 "publisher":"/run/current-system/sw/bin/niks3"}
```

*Direct delivery.* In `sender.json` replace the `publisher` field with `"directSocket":"/run/hydra/receiver.sock"`. In `listener.json` replace the `cache` field with `"preStaged":true`. Omit both `NIKS3` exports. Keep the logical receiver, its registry directory and the protected order unchanged. Each endpoint accepts exactly one mode.

* Make the receiving store’s stock Nix daemon socket available to the worker at that absolute path. Use canonical components containing letters, digits, underscores, hyphens or dots. Protect the socket and its parent directories against replacement. Grant only the required store access and configure Nix trust for the imported paths.
* The daemon must serve the store used by the receiving process. For example, two local containers can expose separate stores and share the receiving daemon socket. No Nix client plugin or SSH store is required. For separate Linux hosts use the channel below or provide equivalent protection for both connections.
* The sender pins its gRPC host and port and the daemon socket path in the pending ACK. Keep those locators through reconciliation and observation. Earlier cache ACKs remain usable with cache settings. Switching between direct and cache configurations for a saved ACK fails.

## Connect direct delivery across Linux hosts

The optional HAProxy profiles carry gRPC and the stock Nix daemon protocol on separate mutually authenticated TLS connections. Set both JSON hosts to `127.0.0.1`, the listener port to `50076` and the sender port to `50077`. Give each side a private local network and socket directory. Only authorized processes may access loopback services, the raw daemon socket or the sender’s forwarded socket.

Provision each host’s own certificate chain and private key in `/run/hydra/tls/identity.pem` and the trusted CA bundle in `ca.pem` there. Keep these files outside the Nix store. Assign unique peer names and protect CA issuance and both profiles. The sender checks the receiver’s DNS identity and offers a distinct ALPN identifier on each connection. The receiver checks the worker certificate’s subject common name and the negotiated identifier for each port.

On the receiver, provide a dedicated stock daemon serving the listener’s store at `/run/hydra/import.sock`. Use `nix daemon` with `--force-untrusted`, the `daemon-trust-override` experimental feature and `require-sigs = true`. Configure the trusted signing keys and sign the worker closure as required by the receiving store. Restrict the daemon’s resources and access independently. The worker gains the full untrusted daemon interface, which can accept requests beyond a particular delivery order. Never forward a privileged daemon.

Start the listener and daemon, then keep the following process running on the receiver. Substitute the receiving host’s address and the worker’s identity.

```
nix run .#hydra-delivery-channel -- receive /run/hydra/tls worker.example.org 192.0.2.30 5443 5444 50076 /run/hydra/import.sock
```

On the worker run the corresponding process with the receiver’s identity, the same remote address and ports, and the `directSocket` path.

```
nix run .#hydra-delivery-channel -- send /run/hydra/tls receiver.example.org 192.0.2.30 5443 5444 50077 /run/hydra/receiver.sock
```

Protect the binding between these local endpoints, peer identities, physical stores, registries and authorized order throughout recovery. The saved sender locators cannot detect a reconfigured proxy. The {ref "check-delivery-channel"}[channel test] exercises both profiles on loopback. Authenticated provisioning and history continuity remain {bpref "named-delivery-deployment-refinement"}[deployment obligations].

## Save the acknowledgement and deliver

Reserve one unused canonical absolute acknowledgement path per occurrence and receiver. Keep it and its `.lock`, `.new`, `.publication` and `.publication.new` companions disjoint from every other file, including through filesystem aliases. Reserve those names for existing ACKs too. Use a filesystem supporting shared and exclusive locks and atomic rename. Stop older writers before upgrading.

For a new {bpref "named-delivery-issuance"}[issuance], keep `order.json.issuance` beside the export. The {bpref "named-publication-index"}[sender] copies this protected event before the first pending ACK. It contains the registered launch and worker observation. Restrict access to trusted readers. An existing ACK without this association stays unindexed. Never attach an event manually or reuse the ACK for another occurrence.

```
d=/var/lib/hydra/send-1
export NIKS3_SERVER_URL=https://uploads.example.org
export NIKS3_AUTH_TOKEN_FILE=/run/credentials/niks3-token
nix run .#hydra-realization-worker -- --deliver-named "$d/sender.json" "$d/order.json" "$d/ack.json"
```

The {bpref "named-delivery-controller"}[controller] saves the order and probes. Only a {bpref "named-receiver-probe"}[matching installation request] triggers live source verification. The cache route uses `NIX_REMOTE=local` and `niks3 push` before the receiver imports missing paths. The direct route runs `nix copy` for the selected root under the source registry lock. Both routes require the receiver to verify the complete closure including reused paths and retain it. Success prints the {bpref "named-delivery-confirmation"}[confirmed report].

## Recover and recheck

Preserve both histories without rollback, including each receiver `.delivery.json` record. Retry uncertain replies with identical `--deliver-named` arguments. This includes a process exit after saving the event and before writing the pending ACK. Preserve the first confirmed ACK and its event together. The command does not guarantee recovery after power loss.

* Before confirmation, pushes can repeat and partial imports can leave unrooted paths.
* A confirmed reference on either side limits retries to observation. Retry cannot repair release or a missing confirmed root.

With a confirmed `ack.json` and live receiver, verify current retention without uploading.

```
d=/var/lib/hydra/send-1
nix run .#hydra-realization-worker -- --check-named-delivery "$d/sender.json" "$d/order.json" "$d/ack.json"
```

After calls finish, stop with Ctrl+C. Restart with unchanged order, registry and store before retry.

Allow complete protobuf messages in both `maxBytes` limits, including request echo and receiving report. Timeout or oversize can follow installation. Deadlines apply per client call. Bound publisher and receiver operations separately.

Delivery leaves completion and roots intact. It gives no future availability guarantee.

## Retrying saved orders

Run `nix run .#hydra-realization-worker -- --reconcile-named /absolute/inventory.json` once or on a timer with the sender’s publishing environment. Use a protected inventory such as

```
{"entries":[{"sender":"/srv/hydra/sender.json","ack":"/srv/hydra/ack.json"}]}
```

Use canonical absolute paths. Keep all states and their `.lock`, `.new`, `.publication` and `.publication.new` companions disjoint from inputs, including through filesystem aliases. Each row selects a protected sender configuration and an existing ACK created by `--deliver-named`. Route it to the receiver provisioned for that order. No export, issuance or new source selection is required for a retry.

The JSON summary counts new confirmations (`confirmed`), checked historical records (`skipped`) and `unresolved` entries. Any unresolved entry gives exit 1. Invalid inventory aborts before attempts. A skip supplies no fresh observation. Use `--check-named-delivery` with the original order file for a fresh observation. A pass limits attempts to one per entry. A blocking publisher can delay later entries.

The {ref "scheduled-niks3-checks"}[integration test] uses a timer to invoke this {bpref "named-delivery-reconciliation"}[recovery pass] outside the web gateway and queue.

# Pausing a competing local build
%%%
tag := "cpu-arbitration-deployment"
%%%

CPU arbitration defaults off. Require an isolated Linux host running two managed local Nix builds across one or more workers. Use separate systemd services under `system.slice` with readable thread membership, cgroup v2 CPU and memory counters, `cgroup.stat.local` with `frozen_usec` and exclusive writable freezer controls. Exclude shared daemon work, supervisor and controller.

Build with matching pinned runtime and inputs at the checkout root.

```
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix build --print-out-paths --out-link .lake/cpu-arbitration .#hydra-cpu-arbitration
```

* Set `managedNix.systemdRun` on each worker to the absolute `bin/hydra-cpu-systemd-run` path. Keep packaged helper and Nix. Run as root. Other commands pass through unregistered.
* Supervise `bin/hydra-cpu-arbiter 2` separately as root on that host. The leader’s runnable demand threshold leaves CPU quotas and Nix parallelism unchanged.

Keep `/run/hydra-cpu` private to root. Never fabricate or edit records. Drain workers and watchdogs before removing stale records.

:::table +header
* * Stage
  * Preconditions and limits
* * Comparison
  * Require exactly two registrations, both live. Sample every 200 ms. Clear on gaps outside 100–500 ms, inconsistent identity or missing measurements.
* * Watchdog
  * The arbiter can start a transient watchdog even when policy recommends clearing. Starts can repeat. Readiness spends no registration.
* * Decision
  * Wait up to 15 s after signalling readiness. Arbiter sends only a subsequent sample with original time for the same pair. Missing or changed pair closes the pipe.
* * Freeze
  * Open controls, recheck identities and require sample age under 500 ms. Spend one opportunity per registration, then recheck freshness. Expiry can consume the opportunity.
* * Thaw
  * Two-second monotonic deadline to request thaw. The {bpref "paused-resumption"}[physical bound] also requires bounded response.
:::

Keep the watchdog alive, independently scheduled and able to reach the kernel. Failure or blocking can leave work suspended. Hold capacity through whole-attempt quiescence. To disable, stop arbitration, verify thaw of original invocations and restore the ordinary runner for future builds.

Requests reaching decision checks can emit `hydra-cpu-watchdog` on stderr after rejection or cleanup. Fields cover invocation, reason, request, release and sample age. `reason=deadline requested=1 release=cleared` confirms a cleared request on readback after deadline. Verify physical thaw and CPU progress separately.
