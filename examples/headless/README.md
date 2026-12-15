# Queue a build without the web UI

Run one fixed job to see the scheduler grant a slot and a worker build
the output. A retry finds the same request. The example takes no arguments.
For external CI, see [gRPC submission](#grpc-submission).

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

## gRPC submission

`nix run .#hydra-build-ingress -- ./ingress.json 127.0.0.1:50115` serves
[`BuildIngress`](../../services/build-ingress/build_ingress.proto) for a
trusted client on loopback. Set `authority`, `history`, and `scope` to the
identity of the configured named queue. Embed the scheduler configuration
in `queue`. Each `targets` entry supplies an approved `build`, an
`originStore`, and scheduler `placements`. The worker needs the approved
derivation and its inputs in the configured store. The [integration fixture](../../lean-tests/BuildIngress.py)
sets up a queue, target, and client together.

Save the request before calling `Submit`. A retry with the same token and
build returns the original registration. A different build for that token
conflicts. On timeout, retry or call `Observe` with the token and expected
key when known. Observe the decision and slot charge independently.

### Check a candidate output path

For a build with an approved `expected_path`, a Lean CI client can use
[`Hydra.Controller.BuildIngress.Native.Observe`](../../packages/queue/implementations/grpc/HydraQueueRpc/BuildIngress/Receive.lean).
Send the bytes from `expectationQuery id key` to `Observe`. Pass the
bounded unary reply to `acceptExpectation limit id key saved reply`, where
`saved` is the original build and `limit` is the reply size limit in bytes.
The reader checks the gRPC status, exact query echo, full key and build,
and requires a successful decision with a grant. The charge may still be held.

The returned `expectedPath` comes from the approved request. Verify the
actual output and its closure at the receiving store before announcing
availability. If the reader returns `none`, inspect the original reply.
Even a successful build can lack an expected path.

The service rejects a supplied delivery destination. For a broader delivery
exchange, see the proposed [submission](proposal/submit.json) and
[observation](proposal/observed.json).
