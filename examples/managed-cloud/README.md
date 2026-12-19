# Private EC2 jobset with an RDS writer

This operator example uses the [fixed PostgreSQL gateway](../../lean-tests/gateways/PostgresNativeWorkerGateway.py)
and the [local greeting](../local/jobs.nix). Two NixOS frontends serve
the same jobset behind an internal Application Load Balancer (ALB).
Each runs a separate polling controller. A third NixOS host runs both
the evaluator and the managed realization worker in the same Nix store.
The example renders Hydra configuration and services. Provision the
network, instances, disks, ALB and RDS separately. **Managed failover
and the live AWS topology remain unverified.**

For an installed managed queue, see the optional [scheduled roles](scheduled/).
The fixed profile below keeps its original controller.

## Configure the hosts

Pin this repository as the `hydra` input in your fleet flake and follow
its nixpkgs. Import one role per machine alongside the existing host
modules. All three hosts need the same revision and settings.

```nix
let
  roles = import (hydra + "/examples/managed-cloud/roles.nix") {
    inherit hydra;
    writer = "db.example.invalid";
    executor = "10.12.0.4";
  };
in {
  nixosConfigurations = builtins.mapAttrs (_: modules: nixpkgs.lib.nixosSystem {
    system = "x86_64-linux";
    inherit modules;
  }) {
    frontA = [ ./front-a.nix roles.frontend ];
    frontB = [ ./front-b.nix roles.frontend ];
    build = [ ./build.nix roles.execution ];
  };
}
```

1. Replace the example DNS name with the RDS PostgreSQL Multi-AZ DB
   instance writer endpoint and set the execution host's private IPv4.
   Use a dedicated empty database `hydra` with role `hydra` able to
   create and own the Hydra schemas. Test the required DDL and privileges
   on the chosen engine version before opening ingress.
2. Install the trusted CA bundle at `/etc/hydra-cloud/rds-ca.pem`.
   Provision `/run/hydra-cloud/pgpass` before service start on every boot,
   mode 0600, owned by `hydra-cloud` on frontends and root on the execution
   host. Keep credentials outside Nix. The [libpq service](default.nix)
   names both absolute paths because Hydra starts psql with an empty
   inherited environment. Keep the service file and client paths available
   during detached execution.
3. Restrict access to trusted operators. Route the stable private HTTPS
   name through ALB to port 8080 on both frontends in separate zones.
   Check HTTP GET `/api/v1/jobsets`. nginx proxies jobset API calls to
   loopback 8089. The Perl browser interface stays local on
   loopback 3000. Permit 8080 only from the ALB. Permit cleartext gRPC
   ports 20060 and 20070 only from the frontends to the execution host,
   and PostgreSQL 5432 only from the Hydra hosts to the writer. Configure
   host firewalls and security groups separately. There is no public
   authentication layer in this example.
4. Use a dedicated trusted execution host with persistent
   `/var/lib/hydra-cloud` and `/nix`. The execution services run as root
   for this fixed, operator-controlled workload. The [bundle](package.nix)
   retains the source, derivation and inputs without requiring the output.
   Activate the execution role. Initialize **only a new installation**
   with `sudo hydra-realization-worker --init-managed-nix /var/lib/hydra-cloud/execution`,
   then `sudo systemctl start hydra-cloud-worker`. Preserve the directory,
   journal, roots and store across reboots. Never give a second machine
   an independent copy of a live execution identity.
5. Activate one frontend, check the web and controller logs, then add
   its peer. Verify `/api/v1/jobsets/demo/hello` through the ALB. POST
   `{"force":false,"triggerId":"canary-1"}` as JSON to
   `/api/v1/jobsets/demo/hello/trigger`. Save the intent before sending.
   Retry with the same token and check the same run ID. Confirm the
   selected output on the execution host. This example provides no
   independent publication or artifact retention service.

## Use an independently guarded PostgreSQL route

For a **fresh** registry and pool, replace the `writer` argument to
`roles.nix` with the following `route` argument. This mode requires
independently addressable data writers and a separate PostgreSQL route
authority. A single managed writer DNS name cannot supply these bindings.
The fixed profile above remains available.

```nix
route = {
  scope = "greeting";
  host = "routes.example.invalid";
  systemId = 1;
  dataSystemId = 2;
  writers = {
    primary = "primary.example.invalid";
    standby = "standby.example.invalid";
  };
};
```

* Replace the sample IDs with the exact positive integers from
  `SELECT system_identifier FROM pg_catalog.pg_control_system()` on the
  route and data clusters, respectively. The Nix profile accepts signed
  64-bit integers. Use distinct lowercase DNS names. Match the scope
  and writer names to the operator’s promotion plan. The gateway and
  worker share one `postgresRoute` and the same durable launch pool.
* Give each Hydra host network access on 5432, a trusted CA bundle and
  external passfile entries for every endpoint. The route service uses
  database `hydra_route` and role `hydra_route_reader`. The data services
  use database and role `hydra`. Keep promotion credentials separate.
  Follow the [route provisioning procedure](../nixos-ha/routed/README.md#run-the-route-authority-on-a-nixos-pair)
  with the deployment’s own authenticated connections. Before startup,
  provision the route and data gate, grant route reads and cluster ID
  access, and permit the data role to use `hydra_authority_gate` and
  execute `admit`. Confirm that the provider permits these operations.
* Keep the affected scope unavailable until the former writer is excluded
  and the successor has applied the protected history. Pending routes
  withhold new authoritative transactions. Protect the route authority
  itself across failures. Service startup, a healthy HTTP probe and
  writable connections cannot establish any of these conditions.

The module configures clients only. It cannot fence hosts, promote
databases, or recover a lost evaluator journal or execution directory.
The local check below exercises the fixed profile.

## Local recovery check

From the checkout root on Linux with the pinned flake inputs available,
build the packaged profile, gateway and evaluator together. The check
supplies PostgreSQL 18, SQLite, Python, HAProxy and nginx. It can reuse
an existing Lean runtime build.

```sh
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix build --no-link --impure --expr '
  let
    hydra = builtins.getFlake (toString ./.);
    system = builtins.currentSystem;
  in import ./examples/managed-cloud/check.nix {
    pkgs = hydra.inputs.nixpkgs.legacyPackages.${system};
    leanRuntime = hydra.packages.${system}.hydra-lean-runtime;
  }'
```

The [check](check.py) uses the [local PostgreSQL fixture](../../lean-tests/compute/PostgresPromotion.py)
to put a primary and its direct synchronous standby behind one private
Unix socket alias. All gateway and controller instances use the same
libpq service file throughout. A single loopback HAProxy listener probes
`GET /api/v1/jobsets` on two independent nginx processes. Both use the
[frontend locations](ingress.nix) from the NixOS role and forward to
distinct gateway ports. Both proxy layers disable retries. The check
compares the nginx log of all POSTs with the expected upstream addresses
and status codes. It exercises local HTTP routing without starting the
NixOS units, deploying an ALB or connecting to RDS.

1. **Provider fixture.** Pause replay and submit through the stable
   listener. Wait for nginx to record 202, close the client without
   reading its reply and save the complete run row. Stop the gateway
   with both controllers offline. Require HTTP 503 at the same address.
   After all application sessions drain, record the old writer’s
   flushed WAL position and exact run row. Reject promotion while the old
   writer is live. Wait for positive shutdown under the sole supervisor.
   The standby has received the cut but has yet to replay it, and the run
   is absent. Reject promotion again. Resume replay and require the same
   cluster, pinned source timeline, applied position and exact row on the
   standby. Promote once, check write availability and switch the alias.
2. **Hydra retry.** Require 503 again after promotion. Start the other
   gateway, wait for its health check and retry the saved trigger through
   the same listener. Require the original run ID and durable replay flag.
   Changing `force` on the same token must return 409 with `trigger_conflict`.
   Check the unchanged row and absence of evaluation grants before
   restarting reconciliation. The log reports elapsed time from the
   first gateway’s shutdown through the successful replay.
3. **Poller crash during evaluation.** The sole controller recovers the
   committed trigger by polling. The Lean evaluator runs a scripted
   Iets-compatible producer on loopback. It emits the greeting report
   and waits before exiting. The check matches the open SQLite report
   to the trigger, the selected output and the two PostgreSQL grants.
   Once both slots are charged, it kills the controller with `SIGKILL`.
   The same HTTP request must replay through the surviving gateway.
   The evaluator then seals the report successfully with no controller
   running. Both grants and charges must still match the original rows.
4. **Recovery without a wake-up.** A replacement controller observes the
   seal, settles the original evaluation and releases its slot. The
   realization request must remain pending with the same winning
   assignment and descriptor. The worker socket never listens, so the
   check requires zero launch records. The held slot represents permission
   to launch. It supplies no evidence of execution or quiescence.

This is a cooperative cut with exclusive fixture control. The old writer
is reachable through the last observed commit and the supervisor never
restarts it. Election, process exclusion across supervisor failure and
an independently protected prefix after sudden writer loss remain open.
See the [database failover obligations](../../docs/manual/HydraDocs/Deployment.lean).
The fixed-service configuration does not run Hydra’s routed promotion
protocol or perform these supervisor checks in production.

A second poller joins the replacement before a fresh submission. After
the replacement stops, the survivor handles a third submission. For each
invocation the check requires one report, one released evaluation grant
and one realization registration. It also counts producer invocations
and checks the original build charge at each checkpoint.

Finally, bring the first gateway back alongside its replacement on the
same promoted writer. Discard a fourth trigger reply after nginx logs
202. Kill only the selected nginx process and confirm that its port
refuses connections. HAProxy must route the retry through the second
nginx process. Compare every run row, then submit a fifth trigger through
the same public address. Require successful evaluation and the original
build charge. The check measures replay and fresh evaluation from the
nginx crash. HAProxy, both gateways and the writer stay up for this cut.

This local check uses no AWS services, message broker, real Iets
evaluation or Nix build of the greeting. Killing the controller process
leaves the gateway, database and execution journal available.

## Check separate evaluator and builder hosts

On Linux, run the [three-VM check](workload.nix) from the checkout root.

```sh
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix build -L --no-link .#checks.x86_64-linux.managed-cloud-workload
```

The [driver](workload.py) submits through one nginx address while the
controller is stopped. PostgreSQL 18 runs on that frontend with a test-only
libpq service file and trusted VM network. The other two VMs run the
installed evaluator with pinned Iets and the managed worker with stock
Nix. The worker starts after the evaluation slot is released and the
build slot is charged. A private mount namespace lets the test hold the
cold output lock while it kills the controller. The same ingress must
replay the original run and reject changed intent. The replacement
poller must preserve the grant. After unlocking, the test compares
the sealed evaluator report, retained Nix result, joined launch, released
slot and greeting on the builder. It checks that the evaluator store
still lacks that output. A fresh token must then produce a distinct
evaluation and launch with its own release. The output may already be
available for this second run.

For this fixed greeting, add a distinct private IPv4 `builder` alongside
`executor` in the role arguments. Import `roles.evaluator` at `executor`
and `roles.builder` at `builder` in place of `roles.execution`. Allow
the frontend to reach 20060 and 20070 on their respective hosts.
Preserve both hosts’ state and stores and initialize the managed
execution directory only on the builder. Omitting `builder` retains
the original combined host. By default each store has the same preinstalled
derivation and input closure from the bundle. NixOS VM closure generation
follows derivation references to their outputs, which would preload the
greeting. The VM check alone sets `retainDerivation = false` and uses
the builder’s Nix to instantiate the bundled source. It requires the
same derivation path and an absent output before dispatch. This check covers no
derivation transport, general remote source availability, ingress
failover or cloud provisioning.

## Live acceptance still required

* Stop both controllers, register work, replace one frontend and retry
  through the same ALB name. Recover the original committed invocation
  before accepting a distinct token. Start a replacement controller
  without sending a wake-up. Check one evaluation and realization grant,
  one consumed launch and release only after the corresponding work joins.
  Repeat during active work and record outage and recovery times.
* The fixed service has no per-transaction epoch gate. DNS changes,
  reconnects and a read-write session check cannot establish old-writer
  exclusion or applied history. Require a provider guarantee or an
  independent admission barrier covering **every** authoritative reader
  and writer, including existing sessions and detached workers. Establish
  that the old incarnation cannot serve or rejoin, determine its final
  committed prefix including lost replies, and verify that the successor
  has applied it before serving. If these conditions cannot be established,
  keep the deployment out of service. The profile cannot enforce this
  automatically. A successful resolution read followed by a pending read
  for the same generation after failover is a failure, even if the new
  writer accepts fresh work.
* Test ingress, controller, database, evaluator, worker and store loss
  separately. Compare exact runs, grants, charges and launch occurrences
  across each cut. An unreachable worker can still build. Hold capacity
  until quiescence is established. Distinguish a reboot with intact disk
  from loss of journal, execution records or output bytes. RDS cannot
  reconstruct the latter.
* Polling remains necessary if wake-ups disappear. SQS could signal a
  rescan, Lambda could consume duplicate hints and Step Functions could
  supervise retries with the original operation identity. None supplies
  the launch or settlement history. This example enables none of them.
  See the [provider comparisons and open obligations](../../docs/manual/HydraDocs/Deployment.lean).
