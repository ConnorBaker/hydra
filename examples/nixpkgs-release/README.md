# Schedule builds from two Nixpkgs releases

On x86-64 Linux, use a trusted checkout and a local Nix daemon with flakes
enabled and permission to build in `/nix/store`. From the checkout root run

```sh
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix run .#hydra-nixpkgs-release
```

The launcher starts the web UI, gateway, Iets evaluator, worker and scheduler.
It shares loopback ports 3002, 8091, 50062 and 50072 with the
[scheduled evaluator comparison](../evaluator-comparison/README.md).
Run one deployment at a time. The scheduler has one evaluation slot and
one build slot. Starting the services submits no new runs.

## Check both revisions

1. Open [earlier](http://127.0.0.1:3002/jobset/nixpkgs/earlier) and click
   **Evaluate jobset** once. Refresh until the run and seven builds succeed.
2. Repeat on [later](http://127.0.0.1:3002/jobset/nixpkgs/later).
   Under **Status** → **Run history**, inspect the evaluator grant for
   claimant 7 and realization grants for claimant 19.
3. While the services are running, check both latest runs from another
   terminal in the same checkout.

```sh
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix run .#hydra-nixpkgs-release -- --check
```

The check reads the two jobset URLs. It requires distinct successful runs
from the pinned source paths, with the same seven successful selections,
derivations and reported paths. It never submits or restarts a run.

Each jobset evaluates `pkgs/top-level/release.nix` at a
[pinned revision](../../nixos-tests/nixpkgs-release-inputs.nix).
The bounded selector returns eight reports per revision. Only the
`out` output of `coreutils`, `diffutils`, `findutils`, `gawk`, `gnugrep`,
`gnused` and `hello` on `x86_64-linux` can enter the build queue.
The eighth report, `tarball`, changes with the revision and stays in
the evaluator journal. Nix may reuse cached paths, fetch or build
dependencies, and produce additional outputs of a selected derivation.

## Traverse the release

After stopping the bounded deployment, opt in with

```sh
nix run .#hydra-nixpkgs-release -- --full
```

Use the same jobset pages. This removes the evaluator's `--select` filter
while keeping the system arguments, disabling import from derivation
and retaining exactly the same seven build selections per revision.
Expect substantial time, memory and disk use. The
[release comparison](../evaluator-comparison/README.md#compare-full-nixpkgs-releases)
observed 83,739 reports per revision including diagnostics with instantiation
disabled. The scheduled example instantiates derivations and stores
reports in SQLite. A successful check of selected outputs cannot establish
that every release job evaluated successfully.

## Shutdown and state

Use trusted local clients and a daemon whose successful return covers
the work. Interrupted direct launches can leave a slot charged. Wait for
the queue to settle before pressing Ctrl+C. Keep each mode's journals
together under `_out/nixpkgs-release/bounded` or `_out/nixpkgs-release/full`
for restarts. The example provides no automatic recovery of interrupted
launches or protection against Nix garbage collection.
