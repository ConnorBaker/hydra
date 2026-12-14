# Compare Iets and nix-eval-jobs in the web UI

Compare Iets and `nix-eval-jobs` on the same [greeting](../local/jobs.nix).
Choose one setup. Nix can reuse an existing build, so elapsed time in the
web examples does not measure relative evaluator speed.

| Goal | Setup | Web port |
| --- | --- | --- |
| Compare outputs on one service | [Direct run](#compare-outputs-directly) | 3001 |
| Observe separate evaluation and build slots | [Scheduled run](#run-the-comparison-through-the-scheduler) | 3002 |
| Let the planner choose an evaluator | [Two evaluator services](#offer-both-jobsets-to-two-evaluator-services) | 3002 |
| Let HiGHS choose evaluators and builders | [Two builders](#offer-two-builders-to-highs) | 3002 |
| Schedule selected Nixpkgs builds | [Two release revisions](../nixpkgs-release/README.md) | 3002 |
| Collect reports and timings on pinned inputs | [Nixpkgs releases](#compare-full-nixpkgs-releases) | No UI |

## Prepare the checkout

Run as a regular user from a trusted Linux checkout with flakes enabled.
For the web examples, use a local Nix daemon that lets you build in
`/nix/store`. In each terminal, start at the checkout root.

```sh
mkdir -p .lake/tmp _out
export TMPDIR="$PWD/.lake/tmp"
```

Before starting a scheduled setup, check the
[trust and shutdown assumptions](#stopping-a-scheduled-run).

For each web setup, open the two linked pages. Click **Evaluate jobset**
once on each and refresh until both runs and both `greeting` builds show
`succeeded`. Keep the inputs unchanged. Each page follows its latest run.
Check that the two run IDs differ. Press Ctrl+C when finished.

## Compare outputs directly

```sh
nix build .#hydra-evaluator-comparison --out-link _out/comparison-config
nix run .#hydra -- ./examples/evaluator-comparison/deployment.json
```

Open [Iets](http://127.0.0.1:3001/jobset/compare/iets) and
[nix-eval-jobs](http://127.0.0.1:3001/jobset/compare/nix-eval-jobs).
The `greeting` rows should show the same `out` path. Read `greeting.txt`
there to see `Hello from Hydra!`.

[The configuration](default.nix) binds each jobset to a different
profile on one evaluator service. Both profiles use the same file,
arguments and output selection. Hydra supplies Iets by default. The
configuration package pins the nix-eval-jobs executable in both the
gateway and evaluator JSON. To try a different input, edit the greeting
file and trigger both jobsets again.

The UI, gateway and evaluator listen on
loopback ports 3001, 8090 and 50061. Keep the SQLite files under
`_out/evaluator-comparison` together. They retain trigger and evaluator
history across restarts. Start fresh runs to compare paths after a
restart, since the gateway can lose its local output path observation.

## Run the comparison through the scheduler

This [bundle](scheduled.json) starts the scheduler’s reconciliation,
evaluation and realization loops with one evaluation slot and one build
slot. The gateway, evaluator and worker use loopback ports 8091, 50062
and 50072.

```sh
nix build .#hydra-evaluator-comparison --out-link _out/comparison-config
nix run .#hydra -- ./examples/evaluator-comparison/scheduled.json
```

Follow the [scheduled output checks](#check-scheduled-outputs).
Keep `_out/scheduled-comparison` together across restarts. It holds
the registry, evaluator journal and capacity ledger.

### Try a gRPC planner

The default planner runs inline. Stop the bundle before editing
[scheduled.json](scheduled.json). Replace the top-level `scheduler`
and add `planner`, keeping the other fields. Choose `reference` or `highs`.

```json
{
  "scheduler": "../../_out/comparison-config/scheduled-queue-grpc.json",
  "planner": { "backend": "reference", "host": "127.0.0.1", "port": 50080 }
}
```

Repeat the `nix run` command and trigger both jobsets again.

## Offer both jobsets to two evaluator services

Stop the single-service scheduled bundle first. The ports overlap.
Use a separate output link to keep the pinned executable available
and choose a new directory for initialization.

```sh
nix build .#hydra-evaluator-comparison --out-link _out/dual-inputs
nix run .#hydra-init-evaluator-comparison -- _out/dual-comparison
nix run .#hydra -- _out/dual-comparison/deployment.json
```

Both services offer both profiles. Each has its own evaluation slot and
protected journal. The services listen on ports 50062 and 50063. The
inline planner can use the second service while the first slot is held.
Quick runs can both use the first service. They share one build slot.

Keep the same checkout, output link, profiles, routes and private
directory in place. The generated profiles and journals use absolute
paths. To restart, repeat only the last command. Initialization refuses
an existing directory, even after an interrupted setup. For a fresh
comparison, use a different directory. Retire the old directory and
its output link only after all work there has settled and its services
have stopped.

### Offer two builders to HiGHS

Stop any previous bundle first. Keep the pinned inputs available and
initialize a fresh directory.

```sh
nix build .#hydra-evaluator-comparison --out-link _out/two-builder-inputs
nix run .#hydra-init-evaluator-comparison -- --two-builders _out/two-builders
nix run .#hydra -- _out/two-builders/deployment.json
```

Trigger both jobsets. The two local workers listen on ports 50072 and
50073. Each has one build slot. The scheduler asks HiGHS on port 50080
to place evaluations and builds. Within a sweep, match a `planning`
selection to the `grantReceipt` with the same request, generation and
operation. On **Machine status**, look for routes 19 and 20. Open a build
to see which worker reports the result.

The generated deployment lists the two worker files in `workers`. This
option requires a scheduler and replaces the single `worker` field.
Each bundled worker shares the queue’s ledger, pool and limits. Give
each a distinct claimant and loopback port. Managed workers also need
separate execution directories.

Both workers use the same Nix daemon. A cached greeting can finish
quickly and both jobs can use the same worker. To restart, repeat only
the launcher command.

## Check scheduled outputs

For any scheduled setup, open [Iets](http://127.0.0.1:3002/jobset/compare/iets)
and [nix-eval-jobs](http://127.0.0.1:3002/jobset/compare/nix-eval-jobs).
Compare the paths on the two successful runs. If the gateway has a
worker result it shows **Recorded realization path**. Otherwise it
shows the **Evaluator-reported path** when known. Neither observation
guarantees current availability or retention.

In another terminal at the checkout root, use curl and jq to read both
derivations, query the daemon and check the files against the input.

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
`Hello from Hydra!` twice.

### Stopping a scheduled run

The scheduled examples trust a successful return to cover all work by
the evaluator and the synchronous Nix built-in. Use only trusted local
clients and a trusted daemon with no delegated work left running.
A failure or interruption can leave a slot charged. Let work settle before
stopping the bundle or changing the deployment. These examples provide no
automatic recovery of interrupted direct launches or protection from
garbage collection.

To queue a fixed build without the browser, try the separate
[headless example](../headless/README.md).

## Compare full Nixpkgs releases

On x86-64 Linux the following command runs both providers twice on each
of two pinned release revisions. Use a new output directory for each trial.

```sh
nix run .#hydra-compare-releases -- --output _out/release-trial
```

This runs the evaluators directly without instantiating derivations. Each
revision has a `comparison/summary.json` alongside the raw reports and
timings. The runs share a store and page cache. See the
[verification guide](../../docs/manual/HydraDocs/Verification/Releases.lean)
for the comparison rules and resource limits.
