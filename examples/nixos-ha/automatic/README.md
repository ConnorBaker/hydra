# Automatic registry promotion on a trusted NixOS LAN

This optional fleet changes the writer provider for the
[trigger registry](../README.md). Two registry listeners still share a
VRRP address. Each listener connects through a loopback HAProxy to the
PostgreSQL server whose Patroni `/primary` check succeeds. Each of three
database hosts runs PostgreSQL 18 under Patroni and one etcd voter.
Patroni owns leader election, strict synchronous replication to one
standby, promotion and rejoin. A required Linux software watchdog is
configured with half the leader TTL. Losing a second database host can
stop writes.

Import one role per host into a NixOS configuration using the same
Nixpkgs as Hydra. Supply the addresses already configured on the hosts,
a free virtual address and a unique VRRP router ID. For example, the
following expression returns modules named `db1`, `db2`, `db3`, `first`
and `second` when called with the Hydra flake.

```nix
hydra: import ./examples/nixos-ha/automatic {
  inherit hydra;
  db1 = "10.20.0.1";
  db2 = "10.20.0.2";
  db3 = "10.20.0.3";
  first = "10.20.0.4";
  second = "10.20.0.5";
  virtualIP = "10.20.0.6";
  interface = "eth1";
  routerId = 63;
  authority = "shared-trigger-history";
  environmentFiles = {
    PATRONI_SUPERUSER_PASSWORD = "/run/secrets/registry-admin";
    PATRONI_REPLICATION_PASSWORD = "/run/secrets/registry-replication";
  };
}
```

Start with empty database and etcd state. Bootstrap settings populate
the initial cluster configuration only. Provision both password files
outside the Nix store, readable by the Patroni service before it starts,
with distinct secrets shared across the three database hosts. Keep the
entire LAN isolated and trusted. The example uses cleartext etcd, Patroni
and registry endpoints, and PostgreSQL trusts the listener addresses for
the registry role. Keep clients on the registry API at the virtual address
on port 50081. Do not mix this fleet with the manual promotion units.

## Crash-stop drill

Run the six-guest check from the Hydra root on x86_64 Linux.

```sh
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix build -L --no-link .#checks.x86_64-linux.nixos-ha-patroni
```

The driver briefly stops the asynchronous replica's Patroni supervisor
so it cannot resume paused replay during a negative check. The promotion
hook must refuse a paused replica that received a restore point without
applying it. The driver restores replay and the supervisor before the
registration. It withholds a committed registration reply, saves the exact
entry through the other listener and checks both replicas against the
writer's flushed WAL position and row. Only then does it power off the
writer VM. It requires an unavailable lookup and a broken old transaction,
then waits for Patroni to promote the synchronous replica. No operator
promotion command is issued.

The test checks the cluster identifier, timeline fork, original row and
receipt, a conflicting submission and a fresh registration from another
host. It boots the former writer on its original disk, waits for replay of
both rows and requires SQLSTATE `25006` on a write to its own address.

At `3bd9c0df` the six-guest test passed in 202.25 s. Both replicas had
applied WAL through `0/4019368` before the driver powered off `db2`.
Patroni promoted `db3` with a timeline fork at `0/40193D0`. The interval
from starting the crash through exact replay and conflict checks at the
original address was 31.78 s in this run. A second host registered a fresh
trigger. On rejoin, `db2` held both rows and rejected a direct write.

## Loss of contact with the coordination service

Run the separate six-guest case with the same NixOS roles and 7.25 GiB
of configured guest memory. From the Hydra root, use the same temporary
directory as above.

```sh
nix build -L --no-link .#checks.x86_64-linux.nixos-ha-patroni-dcs-loss
```

The driver cuts only outbound etcd client traffic from the current writer,
including its connection to the local voter. Peer voting, replication, SQL
and Patroni REST remain reachable on the network. The driver checks for
Patroni's offline demotion, a new PostgreSQL postmaster in recovery on the
same boot and a direct write refusal with SQLSTATE `25006`. The original
transaction must also fail. A surviving voter must still return the same
leader key, revision and lease in a linearizable read after these checks.
A withdrawn route or an unavailable lookup alone cannot pass.

The cut stays in place through automatic promotion, replay and a fresh
registration. The driver checks the old host again before restoring etcd
access, then requires it to catch up with both rows. This exercises a
responsive Patroni process losing its coordination service. Host stalls,
loss of a voting majority and general partition fencing remain open.

At `acff0ce4` the script passed in 176.53 s (177.27 s including cleanup).
The old writer `db2` rejected the direct write and its existing transaction
failed. A subsequent read on `db3` still showed the original leader key at
revision 12 with the same lease. The demotion checks finished 12.96 s into
the fault scenario. Both standbys had applied WAL through `0/5019340`
before the cut. Patroni promoted `db1` with a timeline fork at `0/5019468`.
Exact replay and conflict checks finished at 32.05 s. After a fresh
registration and restored contact, `db2` caught up read-only on the same boot.

## Application replicas during a live build

The [seven-guest test](./replicas.nix) exercises application host loss
with the PostgreSQL writer unchanged. Run it separately on x86_64 Linux
from the Hydra root.

```sh
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix build -L --no-link .#checks.x86_64-linux.nixos-ha-patroni-replicas
```

Each application host runs a Perl frontend, a gateway listener and a
reconciler. Keepalived moves the browser address on port 3003. Its probe
reads a static asset through the local frontend. The driver separately
checks both gateways. Each host reaches the same writer through its own
loopback proxy. The database roles accept the worker's fixed address
through `extraClients`, which defaults to an empty list. Each entry adds
a trusted PostgreSQL client for the registry role on this isolated LAN.

The [driver](./replicas.py) discards the original redirect and lets the
answering host drive a cold build. With the output locked on the worker,
the other reconciler joins. Both must read the same pending dispatch.
The driver checks the worker's admission and both standbys before powering
off the address owner. The same browser retries its saved form through
the surviving host. The original charge, executor and build must survive
the retry. The test then releases the lock, checks settlement, runs a
distinct fresh derivation and replays both forms.

Both gateways use the same evaluator journal and managed worker over RPC.
They stage signed derivations separately. The worker alone owns its
execution directory. The check compares native result records with
the worker's actual output bytes, NAR metadata and references. It omits
the local publication destination and requires an empty publication
journal. Receiver failover, simultaneous writer loss, interrupted RPCs
and network partitions are outside this test. Browser requests can fail
while the address moves.

## Losing the answering host and the writer during one build

Run the combined variant separately on x86_64 Linux.

```sh
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix build -L --no-link .#checks.x86_64-linux.nixos-ha-patroni-replicas-writer-loss
```

The [additional checks](./replicas_writer_loss.py) exercise two successive
power losses with overlapping downtime. Both standbys must replay the
held assignment before the answering application host exits. The driver
then powers off the original PostgreSQL writer. In this configuration
the browser address moves before promotion. After the static asset is
reachable, the jobset request must return HTTP 502 while both remaining
databases are in recovery. Both writer proxies must refuse a query.

The synchronous standby must acquire a new etcd lease and promote on a
timeline that forks at or beyond the saved WAL position. The surviving
reconciler must read the same dispatch in a new session before the form
retry and before unlocking the build. Both failed hosts stay off through
settlement, a fresh build and replay of both forms. Only the old writer
then rejoins. It must replicate the two exact histories and reject a
direct write as read-only.

This case assumes power-off excludes the old writer, a surviving voter
majority, a reachable worker and evaluator, and the configured timing of
address movement and promotion. It exercises native results without a
publication receiver. It does not cover partitions, an isolated writer
that stays alive, or a general bound on recovery time.

## Managed evaluator and two application hosts

[managed.nix](./managed.nix) composes the three database roles with two
browser, gateway and reconciler stacks, one evaluator and one build worker.
Use a **fresh** installation of these seven roles instead of the registry
listeners above. Import one returned module per host, using the same pinned
Hydra and Nixpkgs on every machine. Keep the Patroni secret files and network
isolation described above. All four application and execution hosts have
trusted database access through local writer proxies. The Lean services run
as root with local Nix access. Allow only trusted operators, job inputs and
callers on this private network, including the cleartext worker RPC ports.

The example below uses a fixed source so that each coordinator can acquire
the same signed derivation before accepting requests.

```nix
hydra:
let
  pkgs = hydra.inputs.nixpkgs.legacyPackages.x86_64-linux;
in import ./examples/nixos-ha/automatic/managed.nix {
  inherit hydra;
  db1 = "10.20.0.1";
  db2 = "10.20.0.2";
  db3 = "10.20.0.3";
  first = "10.20.0.4";
  second = "10.20.0.5";
  virtualIP = "10.20.0.6";
  evaluator = "10.20.0.7";
  worker = "10.20.0.8";
  caller = "10.20.0.9";
  interface = "eth1";
  cache = "http://10.20.0.7:5000";
  startAtBoot = false;
  environmentFiles = {
    PATRONI_SUPERUSER_PASSWORD = "/run/secrets/registry-admin";
    PATRONI_REPLICATION_PASSWORD = "/run/secrets/registry-replication";
  };
  project = "demo";
  jobs.sample = {
    selections = [{ name = [ "ci" "job" ]; output = "out"; }];
    source = toString (pkgs.writeText "sample.nix" ''
      {
        ci.job = derivation {
          name = "sample";
          system = "x86_64-linux";
          builder = builtins.storePath "${pkgs.bash}" + "/bin/bash";
          args = [ "-ec" "echo completed > $out" ];
        };
      }
    '');
  };
}
```

Keep the caller disconnected during setup. The browser and VRRP can start
before the gateway. Wait for a healthy Patroni writer and synchronous
standby. The commands below use the default credential paths. Run them
once as root on the evaluator with `jq` available.

```sh
set -euC
umask 077
cd /var/lib/hydra-managed
test ! -e journal-authority
hydra-lean-evaluator --provision-journal /etc/hydra-managed/provision.json > journal-authority.new
mv journal-authority.new journal-authority
nix key generate-secret --key-name fleet > cache.key
nix key convert-secret-to-public < cache.key
source_path=$(jq -er '.profiles[0].source' /etc/hydra-managed/provision.json)
nix-instantiate --store daemon "$source_path" -A ci.job
systemctl start nix-serve hydra-managed-evaluator
```

Retain the authority, signing key and derivation closure. Stop for operator
recovery after an uncertain installation. Never generate a new identity
for existing history. Deliver the exact `journal-authority` file privately
to the same path on each application host as root with mode 0600. The
services bind this pin to their local configuration on startup. All roles
use service `writer` in `/etc/hydra-managed/writer.conf`. Keep this path,
the connected database history and the epoch-zero journal pin fixed.

To replace an application host with an empty Hydra state directory, you
can supply runtime paths in the arguments to `managed.nix` from the outset.

```nix
journalAuthorityFile = "/run/secrets/hydra-journal";
cacheSecretKeyFile = "/run/secrets/hydra-cache-key";
```

Use plain absolute strings. Keep file contents out of Nix and the store.
Before starting services, have your credential manager install the retained
journal identity on both application hosts and the evaluator, and the
separate signing key only on the evaluator for `nix-serve`. Use root-owned
0600 files, protect their parent directories and symlink targets, and keep
them distinct from each other and from generated configuration. With these
paths, complete this delivery before the final `systemctl start` above and
on every boot. Systemd loads the credentials at service startup. The journal
file must contain `hydra-journal-v1:` followed by 64 lowercase hexadecimal
digits and at most one final LF. A missing or malformed file blocks startup
even with an older local copy.

A replacement application host still needs the same deployment configuration,
database history, trust settings and staged inputs described below. Restore
the existing credentials without repeating provisioning. Preserve evaluator
and worker execution state for outstanding work.

Install the printed public key in `nix.settings.extra-trusted-public-keys`
on both application hosts and the worker. Retain trusted signatures on base
dependencies. On the worker initialize the execution directory once, then
start the service.

```sh
hydra-worker --init-managed-nix /var/lib/hydra-managed/execution
systemctl start hydra-managed-worker
```

On **each** application host set `drv` to the evaluator's printed
derivation path. Keep the copied closure rooted locally for the deployment.

```sh
nix copy --derivation --from http://10.20.0.7:5000 --to local "$drv"
systemctl start hydra-managed-gateway hydra-reconciler
```

After verifying service health, enable `startAtBoot` on all hosts.
From the authorized caller open `http://10.20.0.6:3003/jobset/demo/sample`.
In this managed profile Keepalived checks both the local browser’s static
asset and the loopback Lean gateway. The gateway must answer a GET on
`/api/v2/jobsets/attempt-logs` within one second with HTTP 200 and its
boolean capability. Either value is valid. The handler reads local
configuration. It does not query the shared writer, so a writer outage
alone need not withdraw both frontends. Use `/api/v1/ready` separately to
check the gateway’s registration reads.

Run `nix build -L --no-link .#checks.x86_64-linux.nixos-ha-patroni-managed`
with the temporary directory above. This variant of the seven-guest drill
uses PostgreSQL for the evaluator journal, registry and both reservation
pools without sharing coordinator files. It compares the journal and its pin
on both standbys at the applied cut, preserves the original evaluator join
receipt through loss of the answering host and writer, and checks a distinct
cold build and read-only rejoin. Physical power-off excludes the old writer.
The evaluator epoch stays fixed. The evaluator, cache and build worker must
remain available. This drill does not exercise their replacement, a managed
worker roster, scaling or output publication to a separate receiver.

## Stalling the active gateway

```sh
nix build -L --no-link .#checks.x86_64-linux.nixos-ha-patroni-managed-gateway-stall
```

With a build charged and blocked, this drill sends `SIGSTOP` to the
preferred gateway alone. Its browser must still serve the static asset.
The other host must acquire the address, accept the retry of the original
form and serve a fresh build. Both reconcilers stay active. After both
receipts replay, `SIGCONT` must restore the preferred host’s address
without replacing either gateway. This checks a process stall on a
connected LAN. It does not establish partition fencing.

## Losing the coordinator that granted a live build

The two checks below use the same seven managed roles and keep the writer,
evaluator and worker online. Run each independently from the repository root
with the temporary directory above.

```sh
nix build -L --no-link .#checks.x86_64-linux.nixos-ha-patroni-managed-coordinator-first
nix build -L --no-link .#checks.x86_64-linux.nixos-ha-patroni-managed-coordinator-second
```

Here a coordinator is the `hydra-reconciler` service running
`hydra-web-gateway --reconcile`. Its colocated HTTP listener registers
requests and serves reads. Both reconcilers start before the first form
submission. The test delays two SQL calls before they open connections,
so one reconciler commits the pending realization request and the other
grants that same request. PostgreSQL triggers record the actual inserts
with the client address and a test tag carrying the service invocation ID.
The driver compares those records with the held assignment on the writer
and both standbys. This controlled ordering checks that both processes can
write to the same ledger. It makes no prediction about how often either
one wins without the delays.

With both delays removed and the original action running, the driver
powers off the host whose reconciler committed the grant. Losing `first`
also moves the browser address. Losing `second` leaves the original
ingress in place. The same surviving reconciler must observe the held
assignment in a new session. The browser retries its original form at the
unchanged address. Only the worker releases the charge after the join.
The surviving reconciler must commit both the reservation and grant for
the next cold build.

## Worker reboot before settlement

Run `nix build -L --no-link .#checks.x86_64-linux.nixos-ha-patroni-managed-worker-reboot`
to exercise the same managed roles with only the worker host powered off.
Both browser stacks, reconcilers, the evaluator and all three database hosts
must stay live. The worker listener stops while the detached build is still
blocked. The driver lets that build finish and checks the local join and
output before cutting power. PostgreSQL must still show the original charge
and no release. The browser retries the lost redirect at the same virtual
address while the worker is off.

After reboot the driver checks the execution boundary, decision, join and
output on the same disk and restores the guest's volatile cache trust.
It checks the charge again before starting the existing service. Recovery
must release that charge once and build the other revision from cold inputs.
PID 1 start records must show one executor and build for the original
occurrence on the first boot, neither on the second, and one pair for the
fresh occurrence. This cut assumes a completed local join and intact disk.
A power failure during the command or loss of its durable evidence needs
separate recovery evidence.

## A standby can receive part of a record

Run `nix build --no-link .#checks.aarch64-linux.postgres-replay-guard` on
Linux (substitute `x86_64-linux` on x86). The [local pair](replay.nix) calls
the real Patroni `pre_promote` program with only the socket relocated. It
checks successful catch-up, deliberate pause and [unpaused partial
records](replay.py) separately. In the completed control, WAL inspection
on both servers puts the earlier receive position strictly inside a record.

After a second partial record, interrupt the only writer **before commit**.
The standby is not paused, but replay remains behind receipt through a
failed reconnect. The hook must still refuse. No second writer is elected.
Only in this isolated lab, restart the original data directory on its
original timeline and check markers 1, 2, 3 and 5, not the interrupted 4,
through the same standby session. This is not an instruction to restart
an unfenced former writer or a proof that all protected commits survived.

Contributed by the [Hydra examples project](https://github.com/ConnorBaker/hydra-examples/tree/78e88adf9229fca64be4574f3982439d0ed91cdf/tests/ec2)
(`replay.nix` and `replay.py`, H7). The hosted deployment drill remains
separate.

## Limits

In the power-loss case, stopping the VM excludes the old writer.
Health checks, lease expiry and a software watchdog alone cannot establish
physical fencing under partition, kernel stalls or arbitrary scheduling
delays. The hook
compares local replay with local receipt at one observation. It has no
independent record of the old writer's protected position. The registry's
SQL adapter selects `synchronous_commit = on` within writes even though
the server default is `remote_apply`. A standby can have flushed a commit
before applying it. The drill checks the applied cut separately and assumes
intact durable storage, no cancellation of synchronous waits and no unsafe
configuration overrides.

This check covers one registry authority. General shared-writer deployment
still needs an exclusion provider for other failure modes, coverage of all
protected scopes and evidence for the other services and retained stores.
