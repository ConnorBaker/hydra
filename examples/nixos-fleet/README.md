# NixOS fleet example

Run the [two-host example](../two-hosts) as persistent NixOS services.
Import these modules for the Lean deployment. The flake's existing
`nixosModules.hydra` aggregates the Rust services.

This example has a fixed controller and verifies provisioning and restart
across two NixOS hosts. The [bare-metal HA target](../../docs/manual/HydraDocs/Roadmap.lean)
adds redundant ingress, replaceable controllers and recovery after host loss.
See [grouped PostgreSQL roles](grouped) for separate coordinator and
evaluator modules that reopen shared histories.

| Host | NixOS services | Listener | Persistent state |
| --- | --- | --- | --- |
| Controller | `hydra-fleet-control` runs the web UI, gateway and scheduler | `127.0.0.1` on 3003 and 8093 | Trigger registrations, web state and scheduling ledger |
| Controller | `hydra-fleet-authority` authorizes the worker against that ledger | Private address on 18075 | Shares the controller's ledger |
| Worker | `hydra-fleet-evaluator` and `hydra-fleet-worker` | Private address on 18060 and 18070 | Evaluation journal and shared local Nix store |

The VM test uses x86-64 Linux on both hosts. Each host needs a local Nix
daemon that allows the `hydra-fleet` user to build. Use private IPv4 addresses
and a trusted, isolated network. The RPC listeners use cleartext HTTP/2. The
optional interface settings open the role ports on that interface for its
peers. Omit them when firewall policy is managed elsewhere. Visit the web
UI locally on the controller or forward loopback port 3003 to your client.

## Declare the hosts

Pin Hydra in your fleet flake and commit the lock file. Merge the role modules
into the existing host configurations that define networking, disks and OS
settings. Replace the example addresses and interface names with those of the
fleet network.

```nix
inputs = {
  hydra.url = "github:ConnorBaker/hydra/<revision>";
  nixpkgs.follows = "hydra/nixpkgs";
};

outputs = { hydra, nixpkgs, ... }:
  let
    fleet = import (hydra + "/examples/nixos-fleet") {
      inherit hydra;
      controllerAddress = "192.168.10.10";
      workerAddress = "192.168.10.11";
      controllerInterface = "wg0";
      workerInterface = "wg0";
    };
  in {
    nixosConfigurations.controller = nixpkgs.lib.nixosSystem {
      system = "x86_64-linux";
      modules = [ ./hosts/controller.nix fleet.controller ];
    };
    nixosConfigurations.worker = nixpkgs.lib.nixosSystem {
      system = "x86_64-linux";
      modules = [ ./hosts/worker.nix fleet.worker ];
    };
  };
```

Build both configurations before activation.

```sh
nix build --no-link \
  .#nixosConfigurations.controller.config.system.build.toplevel \
  .#nixosConfigurations.worker.config.system.build.toplevel
```

On each host, activate its configuration with
`sudo nixos-rebuild switch --flake .#controller` or
`sudo nixos-rebuild switch --flake .#worker`.

With Colmena, import the same role modules into the nodes of `colmenaHive`
and give each node a `deployment.targetHost`. Use `colmena build` to stage
both configurations, then `colmena apply switch --on worker` and
`colmena apply switch --on controller` to activate selected hosts. [Colmena flake tutorial](https://colmena.cli.rs/unstable/tutorial/flakes.html), [Colmena command line](https://colmena.cli.rs/unstable/reference/cli.html).

## Provision once

At boot, systemd starts each role only if its configuration file exists.
Activation creates `/var/lib/hydra-fleet` with mode `0700`. The initializer
creates the `data` child itself. On each host, set these variables and save
the packaged example source in a GC root before the first upgrade.

```sh
controller=192.168.10.10
worker=192.168.10.11
state=/var/lib/hydra-fleet
init=$(readlink -f "$(command -v hydra-init-two-hosts)")
sudo ln -s "${init%/bin/hydra-init-two-hosts}" /nix/var/nix/gcroots/hydra-fleet-bootstrap

provision() {
  role=$1
  shift
  sudo -H -u hydra-fleet env TMPDIR="$state/tmp" "$init" "$role" "$state/data" "$@"
}
```

1. On the worker, run `provision evaluator` and then
   `sudo systemctl start hydra-fleet-evaluator`. Copy the printed `journal`
   identity to the controller through a trusted channel.
2. On the controller, use `read -r journal` to paste that identity. Then run
   `provision controller "$worker" "$journal"` and
   `sudo systemctl start hydra-fleet-control`. Wait for the
   [demo jobset](http://localhost:3003/jobset/demo/hello) to open.
3. On the controller, run `provision authority`, copy the printed `history`
   and `scope` to the worker, and run `sudo systemctl start hydra-fleet-authority`.
4. On the worker, use `read -r history scope` to paste both values on one
   line. Then run `provision worker "$controller" "$history" "$scope"`
   and `sudo systemctl start hydra-fleet-worker`.
5. Check each service's journal for readiness. Click **Evaluate jobset**,
   wait for `greeting` to succeed and verify the reported output path on the
   worker with `nix-store --store daemon --verify-path`.

## Update and recover

Build the new generation on both hosts with the updated lock file. Pause
submissions and let active work settle before replacing the units. Preserve
the state paths, SQLite sidecars, journal and authority identities. Keep one
writable copy of each history. After activation, use `systemctl status` and
`journalctl -u` for each role, then submit a fresh canary. A NixOS generation
rollback restores binaries and units. Recovery of durable state requires a
compatible backup and an explicit restore procedure.
The realization worker checks the remote authority during startup and
retries on failure. Confirm both are ready before enabling submissions.
Interrupted work can leave capacity held. Keep the current history during
recovery and investigate unsettled grants before resuming submissions.

The controller hosts one SQLite authority history and a single UI endpoint.
A restart preserves trigger replay and completed job status. Live worker
observations can disappear after a restart. The worker's output stays in its
store and may be garbage-collected. To
expand this topology, budget separately for replicated gateway ingress, a
fenced durable authority and a retained publication service. Gateway rolling
updates require compatible protocols and durable-state versions throughout
the overlap. The [Helm examples](../../deploy/helm/hydra) cover additional
topologies. The [Nixpkgs release example](../nixpkgs-release) evaluates a
larger workload with its own configuration.

## Verify the example

From the pinned Hydra checkout on x86_64 Linux, build the two-node NixOS VM test.
It exercises systemd provisioning, browser-triggered work on the worker's
daemon and a restart with the same persisted identities.

```sh
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix build --no-link .#checks.x86_64-linux.nixos-fleet
```
