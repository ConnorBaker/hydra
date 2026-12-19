# Replicated trigger registry on NixOS

This example runs the Lean jobset trigger registry behind one floating gRPC
address. Two hosts each run Keepalived, HAProxy and a local registry. The
preferred host has priority 150 and its peer has priority 100. Both registries
use one PostgreSQL 18 writer with a synchronous physical standby. Ingress can
move automatically. An operator coordinates **one planned writer handoff**
from the original timeline after stopping submissions.

This covers the trigger registration part of the
[bare-metal HA target](../../docs/manual/HydraDocs/Roadmap.lean).
Browser requests, scheduler grants, remote evaluation, realization and
artifact retention still need their own recovery checks. The
[two-host example](../nixos-fleet) runs a separate SQLite deployment.

## Declare the fleet

Use four dedicated machines with private static IPv4 addresses on an isolated,
trusted layer 2 network. Reserve the fifth address for the floating endpoint
and choose a free VRRP router ID. The LAN must support unicast VRRP and
gratuitous ARP. Application traffic is cleartext. PostgreSQL trusts the two
registry source addresses for the registry database and the standby source
address for replication. The modules open TCP 50081 on the ingress hosts and
5432 on the database hosts on the selected interface. Keepalived's firewall
option permits VRRP and AH across interfaces. Isolate other interfaces
separately. Use fresh, dedicated database volumes.

In a fleet flake with a pinned Hydra input and `nixpkgs` following
`hydra/nixpkgs`, supply a host module for each name under `hosts/`. Each
host module configures its hardware, disks, networking and OS settings.

```nix
outputs = { hydra, nixpkgs, ... }:
  let
    roles = import (hydra + "/examples/nixos-ha") {
      inherit hydra;
      interface = "eno1";
      primary = "192.168.10.11";
      standby = "192.168.10.12";
      first = "192.168.10.13";
      second = "192.168.10.14";
      virtualIP = "192.168.10.20";
      routerId = 63;
      authority = "shared-trigger-history";
    };
  in {
    nixosConfigurations = builtins.mapAttrs (name: role:
      nixpkgs.lib.nixosSystem {
        system = "x86_64-linux";
        modules = [ (./hosts + "/${name}.nix") role ];
      }) roles;
  };
```

Build all four configurations before activating any of them.

```sh
for host in primary standby first second; do
  nix build --no-link ".#nixosConfigurations.$host.config.system.build.toplevel" || exit 1
done
```

## Bootstrap once

Activate each configuration on its own machine with
`sudo nixos-rebuild switch --flake .#HOST`. Start with the two database
machines. Run the following commands as root on the indicated host.

1. On the initial primary, check that no other writer exists. Run
   `touch /run/hydra-primary-enabled` and `systemctl start postgresql.target`.
   Wait for `postgresql-setup.service` to finish. Its local setup session
   can commit before replication starts.
2. On the empty standby, run `systemctl start hydra-seed-standby.service`
   followed by `systemctl start postgresql.target`. Seeding takes a physical
   base backup. Preserve the data directory on subsequent boots.
3. On the primary, run the query below. Require one row with the expected
   standby address, `streaming` and `sync` before opening ingress.

   ```sh
   runuser -u postgres -- psql -c "SELECT client_addr, state, sync_state
     FROM pg_stat_replication WHERE application_name = 'hydra_standby'"
   ```

4. Activate both registry machines. Check `hydra-registry`, `haproxy` and
   `keepalived` with `systemctl status`. Verify that only the preferred
   machine owns the floating address with `ip -4 addr show dev eno1`.
   Send [registry RPCs](../../packages/control/registry/implementations/grpc/HydraRegistryRpc/JobsetRunRegistry/registry.proto)
   to `192.168.10.20:50081` using the configured authority and preserve the
   original scope, trigger and submission across retries.

Database hosts require explicit startup after a reboot. Verify the current
roles and retained data before starting PostgreSQL. Only renew the primary's
volatile enable file while it remains the sole authorized writer. A lost
standby can block synchronous commits.

## Hand off the writer

The operator must be able to quiesce the registries, inspect the primary and
exclude it from serving. **Leave the service unavailable if any step cannot
be established.** An unreachable host, a floating IP move or a libpq
read-write connection check supplies no proof of fencing.

1. Stop submissions and drain registry calls. Stop `hydra-registry.service`
   on both ingress hosts and keep them stopped. Ensure no other clients can
   write. On the primary record the cluster identifier and protected WAL
   position from the following query.

   ```sh
   runuser -u postgres -- psql -XAt -F ' ' -c "SELECT system_identifier, pg_current_wal_flush_lsn()
     FROM pg_control_system()"
   ```

2. On the standby, check that `SELECT pg_last_wal_receive_lsn()` has
   reached the recorded position. Use PostgreSQL's `pg_lsn` comparison
   to check the order. Keep the primary available for replication until
   the standby has received the entire prefix.
3. Fence the primary through independently controlled power or equivalent
   physical isolation. Verify exclusion and prevent reactivation. Only then
   attest the fence on the standby as root using the recorded values.

   ```sh
   read -r cluster cutoff
   printf 'CLUSTER=%s\nCUTOFF=%s\n' "$cluster" "$cutoff" > /run/hydra-primary-fenced
   systemctl start hydra-promote-standby.service
   ```

4. The service checks the cluster identifier, recovery state, timeline ID 1,
   timeline setting and replay position before calling `pg_promote`. If WAL
   has only arrived, wait for replay before retrying. Inspect recovery state
   after any timeout. Confirm `SELECT pg_is_in_recovery()` returns false on
   the successor. Remove the attestation and restart the registry services.
   Verify exact trigger replay and a fresh registration at the original address.

The operator supplies the trustworthy cutoff and fence. The file records an
attestation and cannot establish power state. Keep the former primary out of
service. The promoted host now runs with **one copy**. Rebuilding redundancy,
automatic election, partition recovery and journal loss remain open.

## Run the fixture

From a pinned checkout on x86_64 Linux with KVM, run the five-guest VM
fixture. The fifth guest is an independent RPC caller.

```sh
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix build --no-link -L --impure --expr 'import ./examples/nixos-ha/test.nix {
  hydra = builtins.getFlake ("git+file://" + toString ./.);
}'
```

The test holds a reply after commit, observes the exact entry through
the other registry, crashes the
active ingress guest and retries through the same address. It then pauses
WAL replay, commits another registration, stops the remaining registry and
uses VM power-off as the fence. It checks missing attestation and unapplied
WAL separately, boots the retired primary with its disk, attempts a stale
start and checks all receipts plus fresh work on the successor. These
failures occur in sequence in one run.
