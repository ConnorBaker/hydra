# Queue a build without the web UI

Try one fixed job on a trusted `x86_64-linux` or `aarch64-linux` host with
Nix flakes enabled and IPv4 loopback available. Run as a regular user
from the checkout root. Use a writable `TMPDIR` that permits execution.
Keep `#` and `^` out of its path because Nix installables use those delimiters.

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

The command takes no arguments and exposes no submission API. Each run
removes its temporary Nix store and SQLite files on normal exit.

## Follow the request

1. [The driver](run.py) uses `nix-instantiate` to evaluate the greeting
   in a private store before contacting Hydra.
   [Register.lean](Register.lean) registers a request for `out` in SQLite,
   offering one worker and requesting one `jobs` slot.
2. `reconcile` asks the planner for a placement and reserves the slot in
   the ledger. `execute-realizations` dispatches the grant to the worker,
   which asks a separate authority for launch permission. All three
   services use gRPC over loopback.
3. The worker asks Nix to build in the same private store without
   sandboxing. The driver checks the output, repeats registration and
   checks that the same request returns without a new placement.

For CI, start with the Lean registration code. Give each new intent a
distinct identity and reuse the exact record on retries. Preserve the
registry and ledger across restarts and provision the derivation on the
worker. This example enables `trustDirectSuccess` because the foreground
command finishes all charged work before returning. Only enable it if
your own worker can guarantee that too.

See [Running a headless admission queue](../../docs/manual/HydraDocs/Deployment.lean)
for other entry points.

## Proposed gRPC submission

The [schema](proposal/build_ingress.proto) and [example request](proposal/submit.json)
illustrate an external CI client. Hydra does not serve these RPCs. The request
asks for `dev` in `release-cache`. Its source, path and digest are illustrative.
It omits the output path because the worker can discover it during realization.

Save the exact request before calling `Submit`. On a timeout, retry it or
call `Observe` with the same identity and compare the returned specification.
Once known, include the expected key. A registration receipt confirms enrollment.
In the [example observation](proposal/observed.json), the build succeeded,
the worker still holds capacity, and the cache has lost a previously delivered
output. CI should recover delivery before announcing the release. A check on
a receiver that already has the bytes cannot establish cache readability.

See [the proposed contract](../../docs/manual/HydraDocs/Interfaces.lean) for
the assumptions a service would have to satisfy.
