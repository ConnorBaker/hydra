# Browser replay through a fenced PostgreSQL handoff

This opt-in [NixOS test](../../../nixos-tests/postgres-native-worker-gateway.nix)
submits a rendered form, starts an evaluation and holds a real Nix builder
while replacing a gateway process and promoting two PostgreSQL standbys.
The browser must recover its registration and start a distinct jobset
through the same origin. Both runs must finish.

## Topology and interfaces

| Guest | Responsibility |
| --- | --- |
| `frontend` | HAProxy on 3003, packaged Perl `hydra-gateway-server` on loopback 3004 |
| `machine` | HTTP test client, gateway proxy on 18094, original Lean gateway on loopback 18093, peer gateway, evaluator, managed worker and Nix store |
| `primary`, `replica` | Synchronous data pair for registration, evaluation admission, grants, launches and settlement |
| `routes`, `routesreplica` | Independent synchronous pair for route reservations and promotion receipts |

The [frontend module](../browser/frontend.nix) uses `HYDRA_WEB_PUBLIC_ORIGIN` and
`HYDRA_JOBSET_GATEWAY_ENDPOINT` as in the [browser example](../browser).
Its only upstream is the original gateway address. The peer gateway
provides an independent observation.

The [driver](../../../lean-tests/gateways/PostgresNativeWorkerGateway.py) builds one
`postgresRoute` for scope `gateway-and-worker` with `RoutedPostgres.config`.
Both gateways use it in `remote.registry`. The managed worker uses it in
`ledger` with durable launches. Its one-slot pool matches the gateway's
`remote.reservations`. The gateway's `remote.evaluationAdmission` also has
one slot. The evaluator keeps its journal on `machine`.

This fixture uses the existing test roles directly. The SQLite fleet
controller and standalone gRPC trigger registry own different histories.
Neither participates in this test.

## Execution plan

1. Provision both PostgreSQL pairs. Pin the data cluster identifier, initial
   timeline and writer epoch with `hydra-postgres-promote provision`. Run
   both gateways against the same storage and worker.
2. Fetch the actual `fixed-writer/managed` form. Send its saved HTTP request
   without consuming the response. Observe the committed trigger. Gate
   the launched builder and save the registration, intent, request,
   winning grant, slot and launch snapshot.
3. Kill the answering gateway process. Pause data replay. Require
   `hydra-postgres-promote promote` to close the old admission gate and
   refuse promotion while the candidate has unapplied WAL.
4. Recover the pending reservation across route-primary power-off and
   promotion of its caught-up standby. Check the old writer directly
   and require the native peer gateway to withhold decisions during
   the pending route. Check the data fence and cutoff.
   Power off the old data host, reboot the candidate with its retained
   disk and recover the promotion receipt after discarding a successful
   CLI reply. The admission gate and controlled VM power state provide
   exclusion. Reachability alone gives no permission to promote.
5. After route publication require HTTP 502 while the original gateway is
   down. Reopen that gateway. The browser makes the first successful
   retry. Follow the 303 with its response cookie, verify the rendered
   replay message and compare the complete held snapshot. Check the
   receipt through the peer gateway.
6. Render and submit `fixed-writer/other`. Require a fresh run and a
   committed refusal of its build reservation while the first slot is
   held. Release the first builder and require whole-attempt quiescence
   before the second claim. Check two distinct Nix occurrences and
   outputs, plus settlement of both evaluation grants.
7. Boot the stale data primary. Require its admission gate to remain closed.
   Fetch both completed jobsets through the frontend, including the second
   invocation the former writer never saw. Replay the second form and
   verify both settled execution snapshots remain unchanged.

## Add a second browser host

With `redundantBrowser = true`, a seventh guest named `backup` shares
`192.168.1.200:3003` with `frontend` through Keepalived. Both use the
same Perl and HAProxy role as the fixed-controller browser example.
Here the VRRP health check follows the local proxy and UI processes.
Both replicas depend on the same gateway address. They must still
return HTTP 502 while the gateway process is down.

At step 3, before attempting promotion, require a logged 303 for the
original POST on the sole address owner. Power off that host while
the first builder is charged. Check that the backup owns the address
before the promotions and again after the writer returns. Check its access
log for the successful replay. The original HTTP client keeps the request bytes,
so it can retry without transferring a frontend session.

## Run

From a pinned x86_64 Linux checkout with KVM, run the following.

```sh
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix build --no-link -L --impure --expr 'import ./examples/nixos-ha/routed/test.nix {
  hydra = builtins.getFlake ("git+file://" + toString ./.);
}'
```

Set `redundantBrowser = true;` beside `hydra` to exercise both frontends.
Alternatively, set `headless = true;` to exercise a separate controller.
The example depends on the fixture's private network and trusted database
clients. These variants retain the evaluator, worker, journal and store.

## One routed job with a retained output

Set `retained = true;` beside `hydra` in the test expression above. This
four-guest variant uses the Lean HTTP API directly and has its own topology.
Use it without the browser, failover or `headless` variant flags. The
listener and the separate reconciler already run in headless mode.

| Guest | Responsibility |
| --- | --- |
| `controller` | Data PostgreSQL, passive listener, independent reconciler service, local receiving store and retention registry |
| `routes` | Independent PostgreSQL routing authority for the one writer |
| `evaluator` | Iets evaluation, journal and signed input cache |
| `worker` | Managed Nix execution, execution directory and signed result cache |

The [NixOS test](../../../nixos-tests/routed-retained.nix) uses stock Nix
clients. Each cache uses the NixOS `services.nix-serve` module with
`pkgs.nix-serve-ng` and its own signing key. The cache server exposes
registered paths on demand. Only use this setup on an isolated test
network. The fixture trusts local clients and the guest network for its
database connections and provisions the public keys through the test
driver.

Before registration, the operator instantiates the input derivation on
`evaluator` and copies it to the controller for launch preparation. The
worker starts with neither that derivation nor the selected output. It
fetches the derivation closure through its configured `derivationCache`
after admission. The reconciler copies the result from the worker's HTTP
cache into a separate local store. The [driver](../../../nixos-tests/routed-retained.py)
compares the exact registration, journal report, worker grant and receipt,
then checks both the selected output and its referenced input in the
receiving store.

The listener and reconciler share one protected receiver on `controller`.
Both must resolve its store selector, authority number and persistent
root directory to the same physical state. The test stops reconciliation,
the worker and both cache servers, collects the receiving store and reopens
the listener. Removing the indirect root must hide the output path while
preserving the success and receipt. This variant does not promote a writer,
move the receiver to another host or test an election.

## Lose the evaluator’s derivation cache before staging

Run the source-loss variant on x86-64 Linux with KVM.

```sh
nix build --no-link -L .#checks.x86_64-linux.nixos-ha-routed-source-loss
```

The [driver](source_loss.py) serves the controller’s staged derivation
from a second signed HTTP cache. Before registration it compares every
NAR hash, size and reference with the evaluator’s local closure. It checks
the mirror signatures on the derivation and input separately. Nix can
trust content-addressed paths without signatures. For each HTTP record
served by the pinned `nix-serve-ng`, Nix must reject the result cache’s
key and accept the mirror’s key.

The worker starts with the mirror as its only configured derivation cache.
After registration and replay, stop the evaluator’s cache while leaving
the evaluator service and journal in place. A separate stock Nix copy on
the cold worker restricted to the lost cache must fail. The derivation,
input and output must remain absent and neither pool may have a grant.

Reconciliation must produce the same report and dispatch evidence checked
by the retained variant, including a single joined launch, its native
receipt and both released charges. Before offline replay, compare the staged
worker closure with the original and check that the evaluator’s cache
is still unavailable.
The operator chooses and verifies the mirror in advance. This test covers
a cache outage without automatic source selection or loss of the
evaluator’s local store.

## Lose an open evaluator journal

Run the four-guest journal-loss variant separately on x86-64 Linux with KVM.

```sh
nix build --no-link -L .#checks.x86_64-linux.nixos-ha-routed-journal-loss
```

The [driver](journal_loss.py) uses the retained topology and an evaluator
with a provisioned journal identity. It first builds and publishes a real
output. A second jobset runs Iets under a wrapper that holds the producer
open after its first report. The selection deliberately omits that job so
no second realization starts. The test checks the charged evaluation slot
before cutting power to the evaluator.

This variant puts SQLite and its sidecars on the evaluator's volatile
`/run` filesystem to model complete journal loss. The same VM boots with
its disk and address intact. A newly provisioned journal must have a
different identity. The controller keeps the original identity pinned.

The listener on the controller must replay each original HTTP receipt
and register a third trigger. All three evaluator observations must
report the wrong authority, including the previously sealed evaluation.
The test compares the exact PostgreSQL rows around these requests,
checks that the replacement journal stays empty and verifies continued
access to the original result in the receiving store. The independent
route database, data writer, listener, reconciler and worker stay live.

The third registration conveys no permission to start a producer on the
new journal. The original evaluation slot remains charged. This test
does not authorize a replacement, establish producer quiescence or
promote a writer.

## Replace the combined host after settlement

Set both `redundantBrowser = true;` and `replaceExecution = true;` in the
test expression above. This variant adds two guests after the preferred
frontend and original route primary have gone offline. It runs at most seven
guests concurrently. The data primary has returned with its stale gate closed.

The original gateway uses a separate address, `192.168.1.201`, on its own
host for the evaluator and worker. All three jobset profiles are bound before
the first trigger. Once both original builds have joined and the grants have
settled, the test stops the gateways, evaluator and worker. The driver
retains a cold copy of the evaluator journal, managed execution directory,
inputs, derivations and outputs. It also saves the original browser request
bytes, native receipts, route history and nine tables covering registration,
realization and evaluation. It powers off the combined host, checks loss of
the gateway listener and keeps that host off.

* `execution` restores the journal and execution directory at the same paths.
  It verifies their checksums and imports the Nix paths into a separate
  writable store. It takes the execution address and starts the evaluator and
  worker with their original configurations.
* `successor` takes the original gateway and client address. It starts the
  gateway without the local execution state. Through the surviving browser
  frontend it retries both saved forms and checks both completed builds.
  Each native replay must return the saved receipt. Both histories must
  remain unchanged.
* A new form for `fixed-writer/fresh` must produce a third run and a
  previously absent result. The test requires exactly one new evaluator
  launch and one new Nix build, the same execution boundary, released
  capacity, whole-action quiescence and the original rows intact. All three
  outputs must verify in the replacement store.

This is a controlled cold transfer after settlement. The test driver
provides protected storage and exclusive power control. The gateway and
execution services restart on different hosts, while evaluation and
realization still share a store. The fixture does not cover losing an
in-flight executor, losing the saved journal, independently failing the
evaluator and builder, or publication to an external receiving store.

## Lose the evaluator or builder host separately

Keep both options above and set `roleLoss = "evaluator";` or
`roleLoss = "builder";` in separate runs. Each test creates eleven guests
and runs at most seven concurrently. After the cold handoff, the gateway on
`successor` addresses two independent hosts.

| Host | Endpoint | Restored state |
| --- | --- | --- |
| `producer` | `192.168.1.202:20060` | Evaluator journal, sources, roots and prepared derivations |
| `execution` | `192.168.1.201:20070` | Worker execution directory, prepared derivations and settled outputs |

Both addresses are in the initial configuration. Both stores already have
the builder and core utilities. The fixture restores the same derivations
into both stores. It does not transfer a newly discovered derivation
between the two roles.

Replay both saved requests on the split deployment. Before the outage,
require an unchanged report journal or execution directory on the selected
host and no new evaluations or builds. Power off only that host. Probe its
port from the gateway before and during the outage, keeping the other
role reachable. Require the surviving role, gateway, browser and both
promoted PostgreSQL services to retain their host boot IDs and systemd
invocation IDs. Check both databases remain out of recovery.

Only after exclusion, restore the selected archive onto `spare`. Compare
the restored history before opening its listener on the same address.
Replay both saved requests again through the same browser origin, verify
the protected history and finish the third jobset. This archive remains
valid only across the interval without intervening work.

### Lose the worker listener during a build

In the builder variant, the new worker claims the third job and starts a
detached executor. Hold the sandboxed Nix builder on its FIFO. Compare
the on-disk admission with the exact winning grant, then kill only the
worker listener. Retry the third form while the listener is down and after
opening another listener on the same host. Both retries must preserve
the charge, assignment, operation, execution boundary and occurrence.
Require the executor service invocation and PID, builder PID and FIFO
inode to remain unchanged, with no join evidence or output yet.

Release that same builder. Require a join record for the original
admission, the exact settled launch and released charge, one build call
and all three outputs verified in the worker store. This interruption
keeps the detached executor and its host alive. Power loss during a
consumed launch and recovery without its journal remain open.

### Reboot the builder after a durable join

Run the separate builder variant with

```sh
nix build --no-link .#checks.x86_64-linux.nixos-ha-routed-builder-reboot
```

Set `builderReboot = true;` alongside `roleLoss = "builder";` to use this
cut. The replacement builder keeps its execution directory and writable
store on disk. With the listener stopped, release the detached builder.
Check the original admission, version-two join record, selected result
and Nix output. Independently require PostgreSQL to retain the original
pending request, charged slot and claimed launch without recorded
quiescence.

Sync and power off only the builder. Replay the third form at the same
browser address and compare the native receipt and both database
histories. Boot the original disk without importing the earlier archive.
Verify the join bytes, ledger binding and output before starting the
listener. Only then may the authority settle the original occurrence and
release its slot. Require one evaluation and one build command through
recovery. The detached build had already finished before the outage.

Submit a new form for `fixed-writer/other` through the surviving frontend.
Require a fourth invocation, another managed occurrence and retirement,
with all three prior histories intact. These are three preconfigured
jobsets with prepared derivations. Nix may reuse the second output.
Repeating this cut with both revisions of the paired workload, losing
the active builder before join, and losing its disk remain open.

## Deploy a reconciler on a NixOS host

Import the [reconciler module](../../../nixos-modules/reconciler.nix) from
the Hydra flake in the host configuration. This role runs the separately
packaged `hydra-web-gateway --reconcile` without an HTTP listener.

```nix
{
  imports = [ hydra.nixosModules.reconciler ];
  services.hydra-reconciler = {
    enable = true;
    configFile = "/etc/hydra/controller.json";
  };
}
```

Provision that absolute path for the `hydra-reconciler` system user, or
set `user` to an existing account. Use the [gateway deployment
file](../../../docs/manual/HydraDocs/Deployment/Web.lean) with
`remote.headlessReconciliation = true`. Supply absolute paths for the
tools and registry client. Keep the required executables, PostgreSQL service
file and credentials available to the account. Match the gateways' jobsets,
evaluator authority, worker profiles, reservations and protected registry
history. Provision the providers and gateway listeners independently.

By default `hydra-reconciler.service` starts at boot and restarts locally
on failure. Set `startAtBoot = false;` for an operator-controlled start
with `systemctl start hydra-reconciler`. After replacing the file, use
`systemctl restart hydra-reconciler`. The journal message
`Hydra reconciliation started` confirms that polling has started. Observe
individual runs through the gateways. Stopping local polling leaves
outstanding work under its existing authorities.

## Separate reconciliation and execution

By default both gateways reconcile on `machine`. With `headless = true`,
the gateways only register and observe work. The seventh guest, `reconciler`,
runs the first `hydra-web-gateway --reconcile` process. The test uses one
fixed frontend and a fresh pool for this mode. Its policy pins the external
PostgreSQL route authority, data cluster and fixed worker profiles. See
[`RemoteConfig.checkHeadless`](../../../packages/gateways/web/implementations/gateway/HydraWeb/Jobsets/Remote.lean).
The controller sees the same service file and private evaluator and worker
addresses as the gateways. It calls psql directly. The replacement uses
the execution guest's tracing wrapper to record capacity decisions.
The first guest uses the module above with manual startup, the fixture's
root account and local restarts disabled. The driver checks the unit is
inactive before provisioning the file and waits for the polling message
after starting it.

1. In step 2, observe the pending registration through both gateways before
   starting the first controller. Check for zero evaluation and launch
   activity across a polling interval. Start the controller without
   copying the evaluator source, journal or managed execution directory.
2. Power off `reconciler` while the build is charged. Check the unchanged
   execution snapshot and live builder before killing the answering
   gateway and continuing the writer handoff.
3. After promotion, replay the first trigger through the reopened gateway.
   Submit the second jobset in step 6 before starting another controller.
   Both listeners must observe the second registration. Across another
   polling interval require only the original settled evaluation and
   the original live builder with its slot still held.
4. Start a replacement `--reconcile` process on `machine`. Require the
   second evaluation to run and its build reservation to be refused until
   the first attempt joins. Check both terminal outputs, replay and exact
   settlement after the old database host returns.

This is an orchestrated restart on the surviving execution guest. The test
does not elect a controller or combine its loss with browser host loss.

Unexpected execution host loss, automatic fencing of an unreachable writer, rebuilding
redundancy and retained delivery to another store remain separate obligations.

## Run the route authority on a NixOS pair

Run the opt-in six-guest test on x86-64 Linux with KVM.

```sh
nix build -L --no-link .#checks.x86_64-linux.nixos-ha-route-authority
```

It uses the fixed frontend and replaces the test-only route database setup
with [two NixOS roles](authority.nix). The data pair
still uses the fixture's bootstrap. The route database tracks which data
writer may serve a scope, its protected position and the operations that
reserve and publish a successor. The data database controls admission to
that writer. Keep their PostgreSQL clusters independent.

For physical hosts, use the following bindings in a fleet flake with the
same Nixpkgs input as Hydra. Provide the OS configuration, disks and static
addresses in the two host files. The `roles` binding also supplies libpq
service entries and the reader grants for your clients.

```nix
let
  roles = import (hydra + "/examples/nixos-ha/routed/authority.nix") {
    inherit (nixpkgs) lib;
    interface = "eno1";
    primary = "192.168.10.31";
    standby = "192.168.10.32";
    promoter = "192.168.10.33";
    readers = [ "192.168.10.34" "192.168.10.35" ];
  };
  host = file: role: nixpkgs.lib.nixosSystem {
    system = "x86_64-linux";
    modules = [ file role ];
  };
in {
  nixosConfigurations.routes = host ./hosts/routes.nix roles.primary;
  nixosConfigurations.routesreplica = host ./hosts/routesreplica.nix roles.standby;
}
```

1. Dedicate fresh volumes and a trusted, isolated private network. PostgreSQL
   17 listens on each configured address on port 5432. The pair trusts
   source addresses for the named roles and replication. Keep the promoter
   host separate from readers. The VM places both roles on `machine` and
   tests SQL permissions only. Any process on a trusted promoter address
   can claim the owner role.
2. Build and activate each host using the [shared pair procedure](../README.md).
   Follow its first three bootstrap steps on `routes` and `routesreplica`.
   Verify the expected standby IP is synchronous before provisioning.
   On the primary, record the route cluster identifier with
   `runuser -u postgres -- psql -XAt -d hydra_route -c 'SELECT system_identifier FROM pg_control_system()'`.
   Pin this value as `systemId`, `hydra_route` as `database`, and the
   distinct data cluster identifier as `dataSystemId`.
3. On the promoter, append `roles.ownerService` to its libpq service file.
   Use its absolute path as `serviceFile` and `hydra_route_admin` as
   `service` alongside those three fields in `routeAuthority`. Keep the data
   endpoints, verified timeline, operation, scope and writer epochs in the
   [promotion plan](../../../services/postgres-promote/HydraPostgresPromoteMain.lean).
   Run `hydra-postgres-promote PSQL SQLITE provision PLAN` once with the
   actual executable paths and JSON plan path. Apply `roles.readerGrants`
   as the route owner using `psql -X -v ON_ERROR_STOP=1 -d service=hydra_route_admin`
   with `PGSERVICEFILE` set and the SQL on standard input.
4. Give route consumers `roles.readerService` and the same identity fields
   in `postgresRoute.postgres`. Set `service` to `hydra_route` and
   `serviceFile` to the absolute reader file path. Keep the same scope and
   data writer roster. Both aliases prefer the standby when writable.
   Server selection alone cannot exclude a stale writer.

### Hand off the route authority

For this one planned handoff from timeline 1, stop all route mutations
including promotion retries. Preserve the exact current route and operation
rows. Check the old primary against the pinned identifier. Follow the
[shared pair handoff](../README.md#hand-off-the-writer) on the route hosts,
keeping the promoter stopped in place of the registry services. Wait for
receipt of the final flush position before fencing. Independently verify
power exclusion and prevent reactivation before recording the attestation.
On the standby require applied WAL through the cutoff and the same route and
operation rows in `hydra_route` before invoking `hydra-promote-standby`.
Keep the scope unavailable if the cutoff, exclusion or history is uncertain.

Verify the new writer, remove the attestation and compare the history again
through the reader alias. Resume the original promotion request with
`hydra-postgres-promote PSQL SQLITE promote PLAN`. Preserve its operation ID
and contents across retries. The data promotion CLI handles the data gate
and receipt. The systemd promotion unit is only for the route pair.
The successor now runs with a single copy. Do not renew the retired
primary's enable file.

The VM checks missing or malformed evidence, wrong cluster identity and
unapplied WAL. It verifies a pending reservation before and after route
promotion. After publication it reboots the former route host with its
original cluster, explicitly requests a PostgreSQL start and checks that
a previously successful direct reader still cannot connect. It then
recovers the exact promotion receipt, replays the browser request and
finishes fresh work. Later the old **data** writer returns with PostgreSQL
reachable but the stale Hydra epoch denied. These checks rely on operator
fencing and say nothing about automatic election during a partition.

## Partition boundary

The NixOS promotion unit consumes an operator attestation. Its local
PostgreSQL checks cannot determine whether an unreachable primary can
still serve other clients. Automating that unit on a timeout would permit
two writers if the old host merely lost contact with the standby.

An automatic controller would need an independent authority to reserve a
single successor for the scope and durably exclude the old writer across
reboots. It would need a protected cutoff covering every acknowledged
operation, available even when the old host cannot report its final WAL
position. Bind both the exclusion and the cutoff to the same cluster,
timeline, writer epoch and promotion operation. Keep decisions unavailable
until exclusion is confirmed and the candidate has replayed that prefix.
Publish the new route once and recover the same receipt on retry. The route
authority itself needs equivalent protection. Neither a floating address nor
a synchronous standby alone supplies these guarantees.
