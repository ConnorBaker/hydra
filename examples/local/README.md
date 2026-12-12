# Build a greeting with local Hydra

Use a Linux checkout with flakes enabled and a running Nix daemon that
allows your user to build in the standard `/nix/store`.

From the checkout root, run the following as your regular user.

```sh
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix run .#hydra -- ./examples/local/deployment.json
```

1. Open [local/hello](http://127.0.0.1:3000/jobset/local/hello) and click
   **Evaluate jobset**.
2. Refresh the page until the run and the `greeting` build show
   `succeeded`.
3. Copy the output directory path from the table. Run `cat` on
   `greeting.txt` inside that directory to see `Hello from Hydra!`.

Press Ctrl+C in the launch terminal to stop Hydra. The web UI and gateway
listen on loopback ports 3000 and 8089. The launcher keeps private web
state in `_out/local-hydra` under the checkout. Run status lives in the
gateway process and resets on restart. Nix can reuse the realized output.

The gateway runs the packaged Iets evaluator on [jobs.nix](jobs.nix)
and asks the Nix daemon to realize the selected output directly. Nix’s
`builtin:buildenv` links [greeting.txt](files/greeting.txt) into the output
directory without a shell or a package download for the job.

This example needs no separate database, scheduler, worker service or systemd
privileges. It does not demonstrate managed execution or durable scheduling.

For the same job with two selectable evaluator profiles, see the
[Iets and nix-eval-jobs comparison](../evaluator-comparison/README.md).
