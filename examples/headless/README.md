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
derivation and its inputs in the configured store. The [integration fixture](../../lean-tests/gateways/BuildIngress.py)
sets up a queue, target, and client together.

Save the request before calling `Submit`. A retry with the same token and
build returns the original registration. A different build for that token
conflicts. On timeout, retry or call `Observe` with the token and expected
key when known. Observe the decision and slot charge independently.

### Check a candidate output path

For a build with an approved `expected_path`, a Lean CI client can use
[`Hydra.Controller.BuildIngress.Native.Observe`](../../packages/control/queue/implementations/grpc/HydraQueueRpc/BuildIngress/Receive.lean).
Send the bytes from `expectationQuery id key` to `Observe`. Pass the
bounded unary reply to `acceptExpectation limit id key saved reply`, where
`saved` is the original build and `limit` is the reply size limit in bytes.
The reader checks the gRPC status, exact query echo, full key and build,
and requires a successful decision with a grant. The charge may still be held.

The returned `expectedPath` comes from the approved request. Verify the
actual output and its closure at the receiving store before announcing
availability. If the reader returns `none`, inspect the original reply.
Even a successful build can lack an expected path.

### Connect a managed worker to named delivery

The service rejects a supplied delivery destination. An operator with a
managed worker and retained output can use the separate Lean
[`NamedDelivery.Direct` API](../../packages/control/delivery/core/HydraDelivery/NamedDelivery/Direct.lean).
The foreground example above does not provision this worker or a receiver.

The [Niks3 fixture](../../nixos-tests/scheduled-headless.py) exercises
a trusted Python gRPC caller, an approved remote managed build and a
separate receiving store. The foreground control uses `trustDirectSuccess`
and cannot supply the managed claim required for publication.

#### Run the managed executor on another host

Keep the scheduler, its SQLite histories, the registration listener and
the launch authority on the controller. Start from the
[named authority configuration](../../docs/manual/HydraDocs/Deployment/Workers.lean#L244).
Add two fields to the top level of `authority.json`.

```json
{
  "managedIngress": "/var/lib/hydra/ingress.json",
  "destination": {"receiver":"release","directory":"/var/lib/hydra/received"}
}
```

Run `hydra-realization-worker --serve-named-authority` as shown in the
manual. Protect the cleartext gRPC channel and restrict this endpoint
to the configured claimant, including its detached executor. Both hosts
must agree on the ledger history, scope and claimant. Maintain one
writable reservation history and one physical execution boundary.

On the Linux executor keep `namedAuthority` and the approved launch scope.
Set both store selectors to `local` and `storeDir` to `/nix/store`. Use
`derivationCache` for the signed input cache. Initialize the managed
execution directory once. Configure `managedNix.directory` and
`managedNix.retentionDirectory` as absolute, protected, persistent paths.
Omit `ledger`, `trustDirectSuccess` and `warmPool`. Save just the destination
object as `destination.json` on this host.

After submission, run scheduler `reconcile` and `execute-realizations`.
A lost Submit reply permits exact retry. Losing a launch claim reply can
leave a charged attempt without a start. A consumed permission never
licenses a second launch.

#### Use the Lean API

1. Use the result of `acceptExpectation` from the trusted ingress. The
   `CheckedExpectation` record is publicly constructible. Do not trust
   one supplied by the submitter.
2. Preserve the scoped registration, original eligible offers, successful
   worker read, and authenticated retention report as a protected
   `Direct.Selection`. Pin the source reference and receiving authority
   and directory independently. `Direct.issue` checks the join and produces
   an order for the existing [named delivery protocol](../../packages/control/delivery/core/HydraDelivery/NamedDelivery.lean).
   The exported order alone omits the CI token and full build.
3. Retry delivery with the same order after a lost reply. Save the first
   confirmed report with that order and selection as a protected
   `Direct.Entry`. Pass it to `Direct.observe` with the approved target and
   a call bound to the authenticated receiver. Only `observed` reports a
   matching closure at that read. Refusal or a lost reply leaves historical
   success intact. Observation never invokes the publisher.

#### Issue an order on the original worker

For colocated execution, use a managed `named-sqlite` worker with access
to the ingress registration database and the same absolute ledger path.
For remote execution, the authority checks those files over the original
protected route. Keep the original
build and placements approved in the operator's `ingress.json`. A changed
placement or removed approval blocks issuance, including retry. Protect
these files and the worker, registration and receiver histories together.

After success, follow the [worker retention instructions](../../docs/manual/HydraDocs/Deployment/Workers.lean#L355)
to save `grant.json`, `retained.json` and the independently pinned source
reference in `worker.reference`. The grant has six strings, `history`,
`scope`, `request`, `generation`, `operation` and `assignment`. Save the
original authority, token and full approved target's `build` object as
`submission.json`. Use the ingress configuration format with a lowercase
hex digest and a known `expectedPath`. Set the receiving authority and
directory from trusted operator policy.

```sh
set -euC
umask 077
d=/var/lib/hydra/send-1
jq -e --slurpfile submission "$d/submission.json" --rawfile source "$d/worker.reference" '
  . + ($submission[0] | {authority, token, build}) + {
    source: ($source | rtrimstr("\n")), receiver: "release", directory: "/var/lib/hydra/received"
  }' "$d/grant.json" > "$d/issue.json"
```

Reserve a fresh absolute order path and its `.direct`, `.direct.new`,
`.issuance`, `.issuance.new`, `.new` and `.lock` companions. Repeat this
command with the same files after a cut. It rechecks the original winner
and live worker retention before restoring a missing export.

```sh
d=/var/lib/hydra/send-1
nix run .#hydra-realization-worker -- --issue-direct ./worker.json /var/lib/hydra/retention \
  ./ingress.json "$d/issue.json" "$d/retained.json" "$d/order.json"
```

The command above is for the colocated worker. On a remote executor use
the same files and substitute `./destination.json` for `./ingress.json`.
Both the executor and controller check the destination independently.
The worker authenticates the retired grant against the local joined
transcript and verifies the complete retained closure.

Keep `order.json.direct` on the worker. Provision the exported order
independently on both hosts and follow [receiver startup and delivery](../../docs/manual/HydraDocs/Deployment/Workers.lean#L527)
for `--deliver-named` and `--check-named-delivery`. Issuance alone does
not publish the artifact.

The [submission](proposal/submit.json) and [observation](proposal/observed.json)
show a proposed combined gRPC exchange.
