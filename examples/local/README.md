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
2. Refresh the page until the run and the `greeting` build show
   `succeeded`.
3. Copy the output directory path from the table. Run `cat` on
   `greeting.txt` inside that directory to see `Hello from Hydra!`.

The gateway runs the packaged Iets evaluator on [jobs.nix](jobs.nix)
and asks the Nix daemon to realize the selected output directly. Nix’s
`builtin:buildenv` links [greeting.txt](files/greeting.txt) into the output
directory without a shell or a package download for the job.

## Stop or run again

Press Ctrl+C in the launch terminal to free loopback ports 3000 (web UI)
and 8089 (gateway). The launcher keeps private web state in
`_out/local-hydra`. Run status lives in the gateway process and resets
on restart. Nix can reuse the output.

For the same job with two selectable evaluator profiles, see the
[Iets and nix-eval-jobs comparison](../evaluator-comparison/README.md).

To queue a build without the UI, try the [headless example](../headless/README.md).
