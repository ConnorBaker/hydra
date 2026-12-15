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

The [driver](../../../lean-tests/PostgresNativeWorkerGateway.py) builds one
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
The example depends on the fixture's private network and trusted database
clients. Both variants retain the evaluator, worker, journal and store.

## Separate reconciliation and execution

The routed test keeps reconciliation inside the gateways on `machine`.
The independent [headless fixture](../../../nixos-tests/postgres-native-worker-gateway.nix)
uses a fixed database. A routed headless deployment needs the following
additional evidence.

1. Validate the intended route in `RemoteConfig.checkHeadless` in
   [Remote.lean](../../../packages/web/gateway/HydraWeb/Jobsets/Remote.lean).
   Start a fresh pool with matching headless policy for every participant.
   The stored worker policy distinguishes direct and headless modes.
2. Give the separate controller the same external PostgreSQL authority,
   service file, named reservation pools and fixed worker profiles.
   Configure routable evaluator and worker addresses. Keep the journal,
   source, managed execution boundary and Nix daemon on their execution
   host. A local SQLite route file cannot coordinate independent machines.
3. Show both gateways can register and read without a controller while
   no evaluation or realization starts. Lose the active controller during
   a charged build. Recover its exact operation from a replacement
   controller and check settlement and fresh work after writer handoff.

Execution host loss, automatic fencing of an unreachable writer, rebuilding
redundancy and retained delivery to another store remain separate obligations.
