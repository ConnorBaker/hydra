# Browser failover with a fixed scheduler

Run two Perl web frontends with HAProxy and Keepalived. Each frontend submits
jobset commands to the same Lean gateway and reads its observations. The
[existing fleet](../../nixos-fleet) supplies the controller, scheduler,
authority, remote evaluator and realization worker.

| Host | Role | Private TCP ports |
| --- | --- | --- |
| `first`, `second` | Browser frontends, preferred and backup | 3003 from the specified browser client |
| `controller` | Fixed jobset gateway, SQLite ledger and registry | 18093 from both frontends, 18075 for the worker |
| `worker` | Evaluator, builder and local Nix store | 18060 and 18070 for the controller |

Use a trusted, isolated layer 2 network with static private IPv4 addresses,
unicast VRRP and gratuitous ARP. The interface has no login. Host and source
address checks supplement network isolation. HTTP and RPC traffic is
cleartext. Keepalived's firewall option permits VRRP and AH across interfaces.
The floating browser address and VRRP router ID must be free.

## Configure the four machines

Use a fleet flake with a pinned Hydra input and `nixpkgs` following
`hydra/nixpkgs`. Provide hardware, disk, networking and OS configuration under
`hosts/` for each machine.

```nix
outputs = { hydra, nixpkgs, ... }:
  let
    roles = import (hydra + "/examples/nixos-ha/browser") {
      inherit hydra;
      controller = "192.168.10.10";
      worker = "192.168.10.11";
      first = "192.168.10.12";
      second = "192.168.10.13";
      virtualIP = "192.168.10.20";
      caller = "192.168.10.21";
      interface = "eno1";
      routerId = 64;
    };
  in {
    nixosConfigurations = builtins.mapAttrs (name: role:
      nixpkgs.lib.nixosSystem {
        system = "x86_64-linux";
        modules = [ (./hosts + "/${name}.nix") role ];
      }) roles;
  };
```

Build each configuration with
`nix build --no-link .#nixosConfigurations.HOST.config.system.build.toplevel`
and activate it on the named machine with
`sudo nixos-rebuild switch --flake .#HOST`. Start with the controller and
worker. Complete [one-time provisioning](../../nixos-fleet#provision-once)
before activating the two browser hosts.

Check `hydra-browser`, `haproxy` and `keepalived` on both frontends with
`systemctl status`. Only the preferred frontend should own the floating
address while both are healthy. From the configured client open
`http://192.168.10.20:3003/jobset/demo/hello`. The frontends expect exactly
that scheme, IP and port. Each has a private loopback web listener on 3004.
The controller forwards gateway requests from the frontend hosts to its
loopback gateway on 8093.

If a submission loses its redirect, retry the saved form body with the same
`triggerId` at the same URL. Check the returned run number before continuing.
Opening a new form issues a new trigger and can register another run.

## Exercise frontend host loss

On x86_64 Linux with KVM, run from the pinned checkout.

```sh
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix build --no-link -L --impure --expr 'import ./examples/nixos-ha/browser/test.nix {
  hydra = builtins.getFlake ("git+file://" + toString ./.);
}'
```

An independent fifth guest uses curl and cookies to submit the rendered
form. The preferred proxy replaces the first successful redirect with an
HTTP 502 in the test only. The fixture reads the committed SQLite row,
crashes that web host and retries the saved request through the same IP.
It checks the browser's replay message, invocation, scope, trigger,
submission and launch binding. A newly rendered form must produce a second
invocation. Both runs must report the greeting from the remote worker.
Nix may reuse the first output.

The example depends on the original controller, worker journal and store.
Frontend session state stays local. The [replicated registry](..) exercises
a separate RPC deployment with a fenced, operator-driven database handoff.
This browser fixture makes no claim about controller or database failover,
journal loss, or retained delivery to another store.

## Recover the evaluator and worker host

Set `executionRecovery = true;` beside `hydra` in the test expression above.
The worker guest keeps the writable Nix store on disk. For this variant the
browser role sets `probePath = "/static/css/hydra.css";` on both frontends.
This checks local HTTP service even when jobset details depend on an
offline evaluator. The default probe reads `/jobset/demo/hello`.

After the first run succeeds on the surviving frontend, the test waits
for both grants to release their slots. It records the evaluator journal,
syncs the worker disk and powers off that guest. The browser retries the
saved POST through the floating address while both the evaluator and
builder are offline. It checks the 303 redirect and the unchanged SQLite
registration, then follows the redirect after reboot to read the replay
message. This tests submission replay during the outage. Live evaluation
and build details may be unavailable.

The original guest must boot with both fleet units active without another
provisioning step. Before submitting a fresh form the test verifies the
original Nix output, journal authority, attempt and report bytes. The new
run must append an evaluation with a distinct producer operation and a
report matching the displayed greeting derivation and output. Both runs
must release their slots. Nix may reuse the greeting output.

This covers a planned cut after settlement with the original disk retained.
It leaves active execution loss, disk loss and replacement on another host
open.

## Reboot after the first report

Run the separate five-guest check with

```sh
nix build --no-link .#checks.x86_64-linux.nixos-ha-browser-open-evaluation
```

This variant provisions two evaluation units and one build unit. On the
first invocation a wrapper runs the pinned Iets executable and holds its
output pipe open after Iets exits. The browser must see the early greeting
build succeed while the journal still awaits EOF. The test verifies the
output on the worker, syncs the disk and cuts power to that guest with
the wrapper still alive. It retries the same form through the surviving
frontend while both execution roles are down.

After reboot the browser must recover the original receipt, read the open
journal and show the reported build result. The test compares the journal
authority, attempt, source and report bytes, queue cursor, grants, charges
and worker launch history. The original producer cannot resume from this
prefix. Its attempt stays pending and holds one evaluation unit. A new
form must complete a separate invocation using the spare unit without
relaunching the first producer. The store may reuse the greeting output.
This exercises retained storage and an interrupted capture. Loss of the
journal, a running builder or the controller requires separate evidence.
