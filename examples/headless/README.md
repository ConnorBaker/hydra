# Queue a build without the web UI

Run one fixed job to see the scheduler grant a slot and a worker build
the output. A retry finds the same request. The example takes no arguments.
For the proposed client interface, see [gRPC submission](#proposed-grpc-submission).

## Run the example

Use a trusted `x86_64-linux` or `aarch64-linux` host with flakes and IPv4
loopback. The worker builds **without sandboxing** in a private Nix store.
Run as a regular user from the checkout root. The temporary directory
must be writable and allow execution. Avoid `#` and `^` anywhere in its
path because Nix installables use those delimiters.

```sh
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix run .#hydra-headless-example
```

A successful run ends with these lines.

```text
Hello from Hydra!
Verified the output and observed the released slot.
Retry returned the same request with no new placement.
```

The retry happens within this run. On normal exit the driver removes the
private store and SQLite files. Running the command again starts fresh.

## Follow the request

| Step | What happens |
| --- | --- |
| Register | [run.py](run.py) evaluates the greeting with `nix-instantiate`. [Register.lean](Register.lean) records a request for `out` with one worker and one `jobs` slot. |
| Place | `reconcile` asks the planner for a placement and reserves the slot in the ledger. |
| Execute | `execute-realizations` dispatches the grant. The worker asks a separate authority for launch permission and builds in the same store. The planner, worker and authority use gRPC over loopback. |
| Verify | The driver checks the file and slot release, then repeats registration and checks that the same request returns without another placement. |

## Adapt the registration for CI

For CI, start with the Lean registration code. Give each new intent a
distinct identity and reuse the exact record on retries. Preserve the
registry and ledger across restarts and provision the derivation on the
worker. This example enables `trustDirectSuccess` because the foreground
command finishes all charged work before returning. Only enable it if
your own worker can guarantee that too.

For a browser trigger, try the [scheduled comparison](../evaluator-comparison/README.md#run-the-comparison-through-the-scheduler).
For a separate Kubernetes deployment, see the [Helm examples](../../deploy/helm/hydra/README.md#example-setups).
The [deployment guide](../../docs/manual/HydraDocs/Deployment.lean)
covers other entry points.

## Proposed gRPC submission

Hydra does not serve these RPCs. The [schema](proposal/build_ingress.proto)
and example messages describe a proposed contract for an external CI client.

1. Save the [request](proposal/submit.json) before calling `Submit`. It
   selects `dev` for `release-cache`. The source, path and digest are
   illustrative. The worker can discover the output path during realization.
2. On timeout, retry the same request or call `Observe` with its identity.
   Compare the returned specification and include the expected key when
   known. A registration receipt confirms enrollment.
3. Read the [observation](proposal/observed.json) before announcing a release.
   Here the build succeeded, the worker still holds capacity and the cache
   lost a previously delivered output. Recover delivery and check the cache
   itself. A receiver may already have the bytes.

The [interface guide](../../docs/manual/HydraDocs/Interfaces.lean) explains
the assumptions a submission service would have to satisfy.
