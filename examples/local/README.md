# Build a greeting with local Hydra

Use the web UI to evaluate one jobset and build a file in the local Nix
store. On `x86_64-linux` or `aarch64-linux`, you need flakes and a running
Nix daemon that lets you build in `/nix/store`. This run needs no separate
database, scheduler, worker service or systemd privileges.

## Start Hydra

Run the [local deployment](deployment.json) from the checkout root as
your regular user. Leave this terminal open.

```sh
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix run .#hydra-local-direct -- ./examples/local/deployment.json
```

You can also run `nix run .#hydra -- ./examples/local/deployment.json`.
The full launcher packages additional services. This deployment starts
only the Perl site and Lean gateway. Both `hydra` and `hydra-local-web`
use `hydra-web-gateway`. The `hydra-local-direct` launcher uses
`hydra-direct-gateway`. All three read [gateway.json](gateway.json).
An absolute `tools.iets` path overrides the bundled evaluator.

## Check the result

1. Open [local/hello](http://127.0.0.1:3000/jobset/local/hello) and click
   **Evaluate jobset**.
2. Refresh until the run and the `greeting` build show `succeeded`.
3. Open **Builds**, select **out** for the `greeting` job, then open **Build steps**.
   On a cold build, look for `hydra-local-greeting-files.drv` followed
   by `hydra-local-greeting.drv`. A step can show `Unknown` even when
   the overall build succeeded.
4. In **Summary**, copy the output directory path. Run `cat` on
   `greeting.txt` inside it to see `Hello from Hydra!`.

When triggered, the gateway starts Iets to evaluate [jobs.nix](jobs.nix)
and asks the Nix daemon to realize the selected output. Nix first
packages [greeting.txt](files/greeting.txt), then links that package
into the selected output. Both steps use `builtin:buildenv` without a
shell or a package download.

Under **Status**, **Machine status** shows no external Hydra executors
or pool slots for this example.
**Queue Runner Status** counts the latest reported evaluations and builds.
A short build can finish between refreshes. Choose **Run history** to see
earlier runs. Search for `greeting` and select the job name for its
history or the output for a build.

## Compare two runs

Evaluate the jobset again. Open **Evaluation history**, choose the two
runs and click **Compare runs**. With unchanged inputs, expect the same
derivation path. Open each run’s build to compare steps. Nix can reuse
existing outputs even on your first run, so you may see fewer steps or
none. An empty list alone cannot confirm a cache hit.

## Optional local build logs

Only enable logs if everyone who can reach the UI and gateway may read
builder output, which can contain secrets. Add `"localBuildLogs": true`
at the top level of [gateway.json](gateway.json), restart Hydra and
evaluate again. This requires a `local` or `daemon` store without a
worker pool.

On a build or a build activity, click **View log** for up to 64 KiB from
the end of the current Nix log for that derivation. It may come from a
different attempt. The built-in greeting often produces an empty log.

## Stop

Press Ctrl+C in the launch terminal to free loopback ports 3000 (web UI)
and 8089 (gateway). The launcher keeps private web state in
`_out/local-hydra`. Run status lives in the gateway process and resets
on restart. Nix can reuse the output.

To schedule this job with a separate evaluator, worker and HiGHS planner,
follow the [scheduled greeting](../local-scheduled/README.md). For two
evaluator profiles, use the
[scheduled comparison](../evaluator-comparison/README.md#run-the-comparison-through-the-scheduler)
with [scheduled.json](../evaluator-comparison/scheduled.json).

To queue a build without the UI, try the [headless example](../headless/README.md).
