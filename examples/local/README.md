# Build a greeting with local Hydra

Use the web UI to evaluate one jobset and build a file in the local Nix
store. You need Linux, flakes and a running Nix daemon that lets you build
in `/nix/store`. This run needs no separate database, scheduler, worker
service or systemd privileges.

## Start Hydra

Run the [local deployment](deployment.json) from the checkout root as
your regular user. Leave this terminal open.

```sh
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix run .#hydra-local-web -- ./examples/local/deployment.json
```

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
