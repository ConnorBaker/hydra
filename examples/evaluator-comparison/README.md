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

## Run the comparison through the scheduler

For a single-user Linux demo, use the same configuration package with a
separate deployment. Run these commands from the checkout root as your
regular user, with a running local Nix daemon and a trusted checkout.

```sh
mkdir -p .lake/tmp _out
export TMPDIR="$PWD/.lake/tmp"
nix build .#hydra-evaluator-comparison --out-link _out/comparison-config
nix run .#hydra -- ./examples/evaluator-comparison/scheduled.json
```

Open [Iets](http://127.0.0.1:3002/jobset/compare/iets) and
[nix-eval-jobs](http://127.0.0.1:3002/jobset/compare/nix-eval-jobs).
Click **Evaluate jobset** on each. Keep [jobs.nix](../local/jobs.nix)
and its files unchanged until both finish. Refresh until both runs and
both `greeting` builds show `succeeded`. Compare the **Evaluator-reported
path** on each page. This address comes from the admitted report for that
selection. It says nothing about current availability or retention. For
an output whose path is unknown at evaluation time, the page shows only
the derivation. Each page follows its latest run, so check the run IDs
if another trigger arrives.

In another terminal at the checkout root, use curl and jq to read each
selected derivation. Query the daemon for its single output and compare
the actual file with the input.

```sh
(
  set -eu
  for job in iets nix-eval-jobs; do
    url="http://127.0.0.1:3002/jobset/compare/$job"
    run=$(curl -fsS -H 'Accept: application/json' "$url" |
      jq -ec '.latest | select(.status == "succeeded")')
    drv=$(printf '%s' "$run" | jq -er '.builds[0].derivationPath')
    out=$(nix-store --store daemon --query --outputs "$drv")
    test "$out" = "$(printf '%s' "$run" | jq -er '.builds[0].reportedPath')"
    printf '%s run %s\n%s\n%s\n' "$job" "$(printf '%s' "$run" | jq .id)" "$drv" "$out"
    cmp examples/local/files/greeting.txt "$out/greeting.txt"
    cat "$out/greeting.txt"
  done
)
```

Expect different run IDs, identical derivation and output paths, and
`Hello from Hydra!` twice. The daemon can reuse the result, so elapsed
time does not measure relative evaluator speed.
The gateway, evaluator and realization worker use loopback ports 8091,
50062 and 50072. The launcher also starts the scheduler's reconciliation,
evaluation and realization loops. The queue has one evaluation slot and
one build slot. Each submitted jobset selects one output.

By default the scheduler plans inline. To try a supervised gRPC planner,
stop the bundle with Ctrl+C. Update the top-level fields in
[scheduled.json](scheduled.json) as shown below, keeping the other
fields. Choose `reference` or `highs` for the backend. Restart with
the same `nix run` command and trigger both jobsets again.

```json
{
  "scheduler": "../../_out/comparison-config/scheduled-queue-grpc.json",
  "planner": { "backend": "reference", "host": "127.0.0.1", "port": 50080 }
}
```

Press Ctrl+C to stop the bundle. Keep the private directory
`_out/scheduled-comparison` together across restarts. It holds the registry,
evaluator journal and capacity ledger. This example trusts a successful
direct return to cover all work on the evaluator and the fixed synchronous
Nix built-in. Use only with a trusted daemon, trusted local clients and no
delegated work left running. Failure or interruption can leave a slot
charged. Resolve unfinished work before changing the deployment. The
example provides no automatic recovery of an interrupted direct launch
or protection of outputs from garbage collection.

## Offer both jobsets to two evaluator services

Stop the other scheduled example first because the ports overlap. From
the checkout root on Linux, keep a separate output link for the pinned
nix-eval-jobs executable and initialize a fresh directory.

```sh
mkdir -p .lake/tmp _out
export TMPDIR="$PWD/.lake/tmp"
nix build .#hydra-evaluator-comparison --out-link _out/dual-inputs
nix run .#hydra-init-evaluator-comparison -- _out/dual-comparison
nix run .#hydra -- _out/dual-comparison/deployment.json
```

Use the same two jobset pages on port 3002 and the output checks above.
Both services offer both profiles. The services listen on ports 50062
and 50063. Each has its own evaluation slot and protected journal.
The inline planner can use the second service while the first slot
is held. Quick runs can both use the first service. The single build
slot and the direct execution assumptions above still apply.

Keep the same checkout, output link, profiles, routes and private
directory in place. The generated profiles and journals use absolute
paths. To restart, repeat only the last command. Initialization refuses
an existing directory, even after an interrupted setup. For a fresh
comparison, use a different directory. Retire the old directory and
its output link only after all work there has settled and its services
have stopped.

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
