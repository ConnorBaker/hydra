# Run Hydra on two Linux machines

Use the web UI on a workstation to build the [greeting](../local/jobs.nix)
on a second machine. The evaluator writes the derivation to the worker's
Nix daemon. The builder uses that same daemon, so no store transfer,
shared directory or external database is needed.

| Machine | Programs | Accept TCP connections from |
| --- | --- | --- |
| Workstation | Web UI, gateway and scheduler | Local users on 3003 and 8093 |
| Workstation | Launch authority for worker 19 | Worker only on 18075 |
| Worker | Evaluator and builder | Workstation only on 18060 and 18070 |

Use the same trusted checkout revision and Linux architecture on both
machines, with flakes and a local Nix daemon. Use a regular user on each
machine with permission to build in `/nix/store`. Keep both machines'
state private. The services use cleartext HTTP/2. Use an isolated network
with trusted users or an authenticated private tunnel, restrict the ports
as above and keep the web UI on loopback. An IP address or a copied pin
does not authenticate a peer.

## Prepare both machines

Use two terminals on each machine. Start each in the checkout root and
replace both addresses with your own private IPv4 addresses.

```sh
mkdir -p .lake/tmp _out
export TMPDIR="$PWD/.lake/tmp"
controller=192.168.10.10
worker=192.168.10.11
dir="$PWD/_out/two-host-state"
init="$PWD/_out/two-host-tools/bin/hydra-init-two-hosts"
```

On **both machines**, build the initializer once. Keep its output link
for the lifetime of this setup. It keeps the greeting source alive in
the Nix store.

```sh
nix build .#hydra-init-two-hosts --out-link _out/two-host-tools
```

On the **workstation**, prepare the UI and control services.

```sh
nix build .#hydra-local --out-link _out/two-host-ui
```

On the **worker**, prepare the builder. The initializer already includes
the evaluator. The remaining commands can use the local Nix store offline.

```sh
nix build .#hydra-realization-worker --out-link _out/two-host-builder
```

## Start the four services

Run the four blocks in order. Leave each running. Each first command that
writes configuration runs only once. Start with a new state directory on
each machine. Transfer the printed identities through a trusted channel.

**1. Worker, first terminal.** Provision the journal. Copy the complete
line starting with `hydra-journal-v1:` to the workstation.

```sh
"$init" evaluator "$dir"
nix run --offline .#hydra-evaluator-worker -- "$dir/evaluator.json" "$worker:18060"
```

**2. Workstation, first terminal.** Paste that line when `read` waits.
Start the UI, gateway and scheduling loops.

```sh
read -r journal </dev/tty
"$init" controller "$dir" "$worker" "$journal"
nix run --offline .#hydra -- "$dir/deployment.json"
```

**3. Workstation, second terminal.** Wait until
[demo/hello](http://127.0.0.1:3003/jobset/demo/hello) opens. Leave it idle.
Read the ledger's history and scope. Copy the two printed strings together,
in order, to the worker.

```sh
"$init" authority "$dir"
nix run --offline .#hydra-realization-worker -- --serve-named-authority "$dir/authority.json" "$controller:18075"
```

**4. Worker, second terminal.** Paste the two strings on one line when
`read` waits. Start the builder.

```sh
read -r history scope </dev/tty
"$init" worker "$dir" "$controller" "$history" "$scope"
nix run --offline .#hydra-realization-worker -- "$dir/worker.json" "$worker:18070"
```

## Verify and repeat

Open [Machine status](http://127.0.0.1:3003/machines). Under **Scheduler
worker routes**, look for **Answered** beside claimant `19`. This checks
the worker's reply against the controller's ledger and reservation scope.
**Unconfirmed** can mean either service did not reply in time. Shared
queue capacity describes reservations across the pool. The page has no
measurement of CPU load on the worker.

On [demo/hello](http://127.0.0.1:3003/jobset/demo/hello), click
**Evaluate jobset** once. Refresh until the run and the `greeting` build
show `succeeded`. Look for `claimant 19` and the worker's output path.
Copy that output path. In another terminal on the **worker**, start in
the checkout root and paste the path when `read` waits.

```sh
(
  set -eu
  mkdir -p .lake/tmp
  export TMPDIR="$PWD/.lake/tmp"
  read -r out </dev/tty
  nix-store --store daemon --verify-path "$out"
  cmp examples/local/files/greeting.txt "$out/greeting.txt"
  cat "$out/greeting.txt"
)
```

Expect `Hello from Hydra!`. A successful run
does not keep the worker's output alive or copy it to the workstation.
Check before garbage collection.

After work settles, stop the UI first and then the other services with
Ctrl+C. Preserve each machine's state directory at its original path,
including the SQLite files and their sidecars. Keep one writable copy
of each history. To restart, repeat the terminal variables and only the
four `nix run` commands. Trigger again and check for a new run ID. Nix
can reuse the result.

The scheduler has one evaluation slot and one build slot. A build can
start after a selected report arrives while evaluation is still open.
This small job may finish too quickly to show overlap. Use only the fixed
example. It trusts successful evaluator and synchronous built-in builder
returns to cover all charged work. An interruption can leave a slot held.
Do not reset the ledger or reprovision a journal to recover a pending run.
