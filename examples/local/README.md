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

The launcher starts the Perl site and `hydra-direct-gateway` using
[gateway.json](gateway.json). The `hydra-local-web` launcher uses the same
jobset service for this file. Use it to connect to a separate Hydra
evaluation service or planner. For local evaluation, either gateway
accepts an absolute `tools.iets` path to override the bundled evaluator.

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

Iets evaluates [jobs.nix](jobs.nix) and reports one job. Nix first
packages [greeting.txt](files/greeting.txt), then links that package
into the selected output. Both steps use `builtin:buildenv` without a
shell or a package download.

Open **Status** to inspect the queue, running builds, latest evaluations,
builds and steps. **Machine status** shows the configured roles. **Queue
Runner Status** reports the limits and usage the gateway can observe.
These pages cover each jobset’s latest run. For earlier runs, use
**Evaluation history**. Search for `greeting` and select the job name to
see its history or the output name to inspect a particular build.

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

For the same job with two selectable evaluator profiles, see the
[Iets and nix-eval-jobs comparison](../evaluator-comparison/README.md).

To queue a build without the UI, try the [headless example](../headless/README.md).
