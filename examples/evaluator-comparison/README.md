# Compare Iets and nix-eval-jobs in the web UI

On Linux, use a checkout with flakes enabled and a running Nix daemon
that allows your user to build in `/nix/store`. From the checkout root,
build the configuration and start Hydra as your regular user.

```sh
mkdir -p .lake/tmp _out
export TMPDIR="$PWD/.lake/tmp"
nix build .#hydra-evaluator-comparison --out-link _out/comparison-config
nix run .#hydra -- ./examples/evaluator-comparison/deployment.json
```

Open [Iets](http://127.0.0.1:3001/jobset/compare/iets) and
[nix-eval-jobs](http://127.0.0.1:3001/jobset/compare/nix-eval-jobs)
in separate tabs. Click **Evaluate jobset** once in each. Leave
[jobs.nix](../local/jobs.nix) and its inputs unchanged between runs.

Refresh until each new run shows `succeeded` and an output path.
The two run IDs should differ. The `greeting` rows should show the same
`out` path. Read `greeting.txt` inside that directory to see
`Hello from Hydra!`. The daemon can reuse a previous build, so elapsed
time does not measure evaluator speed.

[The configuration](default.nix) binds each jobset to a different
profile on one evaluator service. Both profiles use the same file,
arguments and output selection. Hydra supplies Iets by default. The
configuration package pins the nix-eval-jobs executable in both the
gateway and evaluator JSON. To try a different input, edit the greeting
file and trigger both jobsets again.

Press Ctrl+C to stop Hydra. The UI, gateway and evaluator listen on
loopback ports 3001, 8090 and 50061. Keep the SQLite files under
`_out/evaluator-comparison` together. They retain trigger and evaluator
history across restarts. Start fresh runs to compare paths after a
restart, since the gateway can lose its local output path observation.

## Compare full Nixpkgs releases

On x86-64 Linux the following command runs both providers twice on each
of two pinned release revisions. Use a new output directory for each trial.

```sh
nix run .#hydra-compare-releases -- --output _out/release-trial
```

This runs the evaluators directly without instantiating derivations. Each
revision has a `comparison/summary.json` alongside the raw reports and
timings. The runs share a store and page cache. See the
[verification guide](../../docs/manual/HydraDocs/Verification.lean)
for the comparison rules and resource limits.
